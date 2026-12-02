import {mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
const U=0,F=1,E=2;
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
// scratch reused by every line solve (single-threaded, never nested)
const PE=new Int32Array(72),PF=new Int32Array(72),CE=new Uint8Array(70),FM=new Int32Array(71);
const FW=new Uint8Array(36*72),BW=new Uint8Array(36*72);
// solve one line: ln (0 unknown,1 filled,2 empty), cl block lengths -> out; 1 = contradiction
function sl(ln,cl,out){
  const L=ln.length,k=cl.length,W=L+1,W2=L+2;
  FW.fill(0,0,(k+1)*W);BW.fill(0,0,(k+1)*W2);
  PE[0]=0;PF[0]=0;
  for(let i=0;i<L;i++){PE[i+1]=PE[i]+(ln[i]===E?1:0);PF[i+1]=PF[i]+(ln[i]===F?1:0);}
  for(let i=0;i<=L;i++)FW[i]=PF[i]===0?1:0;
  for(let j=1;j<=k;j++){
    const len=cl[j-1],b=j*W;
    for(let i=1;i<=L;i++){
      let ok=ln[i-1]!==F&&FW[b+i-1];
      if(!ok){
        const s=i-len;
        if(s>=0&&PE[i]-PE[s]===0)ok=j===1?FW[s]:s>=1&&ln[s-1]!==F&&FW[(j-1)*W+s-1];
      }
      FW[b+i]=ok?1:0;
    }
  }
  if(!FW[k*W+L])return 1;
  for(let i=0;i<=L;i++)BW[k*W2+i]=PF[L]-PF[i]===0?1:0;
  for(let j=k-1;j>=0;j--){
    const len=cl[j],b=j*W2;
    for(let i=L-1;i>=0;i--){
      let ok=ln[i]!==F&&BW[b+i+1];
      if(!ok){
        const e=i+len;
        if(e<=L&&PE[e]-PE[i]===0)ok=j===k-1?BW[k*W2+e]:e<L&&ln[e]!==F&&BW[(j+1)*W2+e+1];
      }
      BW[b+i]=ok?1:0;
    }
  }
  for(let c=0;c<L;c++){
    let e=0;
    for(let j=0;j<=k;j++)if(FW[j*W+c]&&BW[j*W2+c+1]){e=1;break;}
    CE[c]=e;
  }
  FM.fill(0,0,L+1);
  for(let j=0;j<k;j++){
    const len=cl[j];
    for(let s=0;s+len<=L;s++){
      if(PE[s+len]-PE[s]!==0)continue;
      const e=s+len;
      const lf=j===0?FW[s]:s>=1&&ln[s-1]!==F&&FW[j*W+s-1];
      if(!lf)continue;
      const rt=j===k-1?BW[k*W2+e]:e<L&&ln[e]!==F&&BW[(j+1)*W2+e+1];
      if(!rt)continue;
      FM[s]++;FM[e]--;
    }
  }
  let run=0;
  for(let c=0;c<L;c++){
    run+=FM[c];
    const f=run>0&&ln[c]!==E,e=CE[c]&&ln[c]!==F;
    if(!f&&!e)return 1;
    out[c]=f&&e?U:f?F:E;
  }
  return 0;
}

// one puzzle: W,H,rows,cols clues. returns solved grid (Int8Array) or null on give-up.
function solve(P,budget){
  const {W,H,rows,cols}=P,g=new Int8Array(W*H);
  const rd=new Uint8Array(H),cd=new Uint8Array(W);
  const rb=new Int8Array(W),ro=new Int8Array(W),cb=new Int8Array(H),co=new Int8Array(H);
  let work=0,nodes=0;
  // propagate to fixed point; ry/cx = -1 means all lines dirty initially.
  // 1 solved, 0 stuck, -1 contradiction, 2 budget out
  function prop(ry,cx){
    if(ry===-2){rd.fill(0);cd.fill(1);}
    else if(ry===-3){cd.fill(0);rd.fill(1);}
    else if(ry<0){rd.fill(1);cd.fill(1);}
    else{rd[ry]=1;cd[cx]=1;}
    for(let more=1;more;){
      more=0;
      for(let y=0;y<H;y++){
        if(!rd[y])continue;rd[y]=0;
        for(let x=0;x<W;x++)rb[x]=g[y*W+x];
        if(++work>budget)return 2;
        if(sl(rb,rows[y],ro))return -1;
        for(let x=0;x<W;x++)if(ro[x]!==rb[x]){g[y*W+x]=ro[x];cd[x]=1;more=1;}
      }
      for(let x=0;x<W;x++){
        if(!cd[x])continue;cd[x]=0;
        for(let y=0;y<H;y++)cb[y]=g[y*W+x];
        if(++work>budget)return 2;
        if(sl(cb,cols[x],co))return -1;
        for(let y=0;y<H;y++)if(co[y]!==cb[y]){g[y*W+x]=co[y];rd[y]=1;more=1;}
      }
    }
    for(let i=0;i<g.length;i++)if(!g[i])return 0;
    return 1;
  }
  // probing: try each unknown cell both ways; forced values and agreements stick.
  // 1 solved, 0 stuck, -1 contradiction, 2 out of probe work. maxPass sweeps, cap work.
  function probe(maxPass,cap){
    let pw=0;
    for(let pass=0;pass<maxPass;pass++){
      let unkB=0;
      for(let i=0;i<g.length;i++)if(!g[i])unkB++;
      let moved=0;
      for(let cell=0;cell<g.length;cell++){
        if(g[cell])continue;
        if(pw>cap)return 2;
        const by=(cell/W)|0,bx=cell%W,sv=g.slice();
        g[cell]=F;const w0=work;const sF=prop(by,bx);pw+=work-w0;
        const gF=sF===0?g.slice():null,cF=sF===-1;
        if(sF===1){return 1;}
        g.set(sv);
        g[cell]=E;const w1=work;const sE=prop(by,bx);pw+=work-w1;
        const gE=sE===0?g.slice():null,cE=sE===-1;
        if(sE===1){return 1;}
        g.set(sv);
        if(cF&&cE)return -1;
        if(cF){if(gE)g.set(gE);else g[cell]=E;moved=1;continue;}
        if(cE){if(gF)g.set(gF);else g[cell]=F;moved=1;continue;}
        if(gF&&gE){
          for(let i=0;i<g.length;i++){
            if(!g[i]&&gF[i]&&gF[i]===gE[i]){g[i]=gF[i];moved=1;}
          }
        }
      }
      const s=prop(-1,-1);
      if(s!==0)return s===1?1:s===-1?-1:2;
      if(!moved)return 0;
      let unkA=0;
      for(let i=0;i<g.length;i++)if(!g[i])unkA++;
      if(unkB-unkA<Math.max(20,unkB*0.02))return 0; // a pass that pays little stops probing
    }
    const s=prop(-1,-1);
    return s===1?1:s===-1?-1:0;
  }
  function dfs(ry,cx){
    if(++nodes>40000)return 0;
    const s=prop(ry,cx);
    if(s===1)return 1;
    if(s!==0)return 0;
    // branch on the line with fewest consistent placements (>1), else one cell
    let bc=33,bl=-1,br=1;
    for(let y=0;y<H&&bc>2;y++){
      let u=0;
      for(let x=0;x<W;x++){rb[x]=g[y*W+x];if(!rb[x])u++;}
      if(!u)continue;
      work++;
      const c=cntP(rb,rows[y],32);
      if(c>1&&c<bc){bc=c;bl=y;br=1;}
    }
    for(let x=0;x<W&&bc>2;x++){
      let u=0;
      for(let y=0;y<H;y++){cb[y]=g[y*W+x];if(!cb[y])u++;}
      if(!u)continue;
      work++;
      const c=cntP(cb,cols[x],32);
      if(c>1&&c<bc){bc=c;bl=x;br=0;}
    }
    if(bc<=32){
      const sv=g.slice();
      let pl;
      if(br){
        for(let x=0;x<W;x++)rb[x]=g[bl*W+x];
        pl=enumP(rb,rows[bl],32);
        for(const p of pl){
          for(let x=0;x<W;x++)g[bl*W+x]=p[x];
          if(dfs(-2,0))return 1;
          g.set(sv);
        }
      }else{
        for(let y=0;y<H;y++)cb[y]=g[y*W+bl];
        pl=enumP(cb,cols[bl],32);
        for(const p of pl){
          for(let y=0;y<H;y++)g[y*W+bl]=p[y];
          if(dfs(-3,0))return 1;
          g.set(sv);
        }
      }
      return 0;
    }
    let best=-1,bn=1e9;
    for(let y=0;y<H;y++){
      let n=0,f=-1;
      for(let x=0;x<W;x++)if(!g[y*W+x]){n++;if(f<0)f=y*W+x;}
      if(n&&n<bn){bn=n;best=f;}
    }
    for(let x=0;x<W;x++){
      let n=0,f=-1;
      for(let y=0;y<H;y++)if(!g[y*W+x]){n++;if(f<0)f=y*W+x;}
      if(n&&n<bn){bn=n;best=f;}
    }
    if(best<0)return 0;
    const sv=g.slice(),by=(best/W)|0,bx=best%W;
    g[best]=F;if(dfs(by,bx))return 1;
    g.set(sv);g[best]=E;if(dfs(by,bx))return 1;
    g.set(sv);return 0;
  }
  // root: propagate, then a capped probe sniff; if probing pays off, it already
  // collapses the puzzle, otherwise plain DFS takes over.
  {
    const s0=prop(-1,-1);
    if(s0===1)return {g,ok:true};
    if(s0===-1)return {g,ok:false};
    const pr=probe(10,90000);
    if(pr===1)return {g,ok:true};
    if(pr===-1)return {g,ok:false};
  }
  const ok=dfs(-1,-1)===1;
  return {g,ok};
}

function parse(t){
  const ls=t.trim().split('\n');
  const [W,H]=ls[0].split(' ').map(Number);
  const cl=l=>l.trim()==='0'?[]:l.trim().split(' ').map(Number);
  return {W,H,rows:ls.slice(1,1+H).map(cl),cols:ls.slice(1+H,1+H+W).map(cl)};
}
const ids=readdirSync(I).sort();
const ps=ids.map(id=>({id,...parse(readFileSync(join(I,id,'puzzle.txt'),'utf8'))}));
ps.sort((a,b)=>a.W*a.H-b.W*b.H);
for(const p of ps){
  const cells=p.W*p.H;
  const budget=cells<=2000?30000+Math.round(cells*45):30000+Math.round(cells*30);
  const {g,ok}=solve(p,budget);
  const out=[];
  for(let y=0;y<p.H;y++){
    let s='';
    for(let x=0;x<p.W;x++)s+=g[y*p.W+x]===F?'#':'.';
    out.push(s);
  }
  mkdirSync(join(O,p.id),{recursive:true});
  writeFileSync(join(O,p.id,'solution.txt'),out.join('\n')+'\n');
}

// count consistent placements of a line, capped at cap+1 (cap+1 means "more than cap")
function cntP(ln,cl,cap){
  const L=ln.length,k=cl.length,W=L+1;
  FW.fill(0,0,(k+1)*W);
  PE[0]=0;PF[0]=0;
  for(let i=0;i<L;i++){PE[i+1]=PE[i]+(ln[i]===E?1:0);PF[i+1]=PF[i]+(ln[i]===F?1:0);}
  for(let i=0;i<=L;i++)FW[i]=PF[i]===0?1:0;
  for(let j=1;j<=k;j++){
    const len=cl[j-1],b=j*W;
    for(let i=1;i<=L;i++){
      let v=ln[i-1]!==F?FW[b+i-1]:0;
      const s=i-len;
      if(s>=0&&PE[i]-PE[s]===0)v+=j===1?FW[s]:s>=1&&ln[s-1]!==F?FW[(j-1)*W+s-1]:0;
      FW[b+i]=v>cap?cap+1:v;
    }
  }
  return FW[k*W+L];
}
// enumerate consistent placements (at most cap), each an Int8Array of F/E
function enumP(ln,cl,cap){
  const L=ln.length,k=cl.length,out=[];
  const cur=new Int8Array(L).fill(E);
  (function rec(j,pos){
    if(out.length>=cap)return;
    if(j===k){
      for(let i=pos;i<L;i++)if(ln[i]===F)return;
      out.push(cur.slice());return;
    }
    const len=cl[j];
    let rem=0;for(let t=j;t<k;t++)rem+=cl[t];rem+=k-j-1;
    for(let s=pos;s+rem<=L;s++){
      let ok=1;
      for(let i=pos;i<s;i++)if(ln[i]===F){ok=0;break;}
      if(!ok)break;
      for(let i=s;i<s+len;i++)if(ln[i]===E){ok=0;break;}
      if(!ok)continue;
      if(j<k-1&&ln[s+len]===F)continue;
      for(let i=s;i<s+len;i++)cur[i]=F;
      rec(j+1,s+len+1);
      for(let i=s;i<s+len;i++)cur[i]=E;
      if(out.length>=cap)return;
    }
  })(0,0);
  return out;
}
