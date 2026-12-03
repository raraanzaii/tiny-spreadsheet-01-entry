import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const E=(c)=>({e:c}),isE=(v)=>v!==null&&typeof v==='object'&&typeof v.e==='string';
const[D0,VA,RF,NM,NA,NU,CI]=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'],CMP=['=','<>','<','>','<=','>='];
const M=Math,fin=(x)=>Number.isFinite(x)?x:E(NU),wh=(v)=>isE(v)?v:M.trunc(v),cn=(a,lo,hi)=>a.length>=lo&&a.length<=hi,rc=(s)=>[s.charCodeAt(0)-64,+s.slice(1)];
const tn=(v)=>typeof v==='number',ts=(v)=>typeof v==='string',tb=(v)=>typeof v==='boolean';
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
function parse(src){const ts=[];let m,i=0;TOK.lastIndex=0;while(TOK.lastIndex<src.length&&(m=TOK.exec(src)))ts.push(m);
const op=(v)=>ts[i]?.[5]===v,bin=(next,ops)=>()=>{let a=next();while(ts[i]&&ops.includes(ts[i][5]))a=['b',ts[i++][5],a,next()];return a};
function prim(){const t=ts[i++];if(t[1])return['l',+t[1]];if(t[2])return['l',t[2].slice(1,-1).replaceAll('""','"')];
if(t[3]){const[p,q]=t[3].replaceAll('$','').split(':'),A=rc(p),B=q===undefined?A:rc(q);return['r',M.min(A[0],B[0]),M.min(A[1],B[1]),M.max(A[0],B[0]),M.max(A[1],B[1]),q===undefined?1:0]}
if(t[4]){const w=t[4].toUpperCase();if(!op('('))return w==='TRUE'?['l',true]:w==='FALSE'?['l',false]:['w',w];i++;const args=[];if(!op(')')){args.push(cmp());while(op(',')){i++;args.push(cmp())}}i++;return['f',w,args]}
const e=cmp();i++;return e}
const un=()=>op('-')||op('+')?['u',ts[i++][5],un()]:prim(),pct=()=>{let a=un();while(op('%')){i++;a=['%',a]}return a};
const cmp=bin(bin(bin(bin(bin(pct,['^']),['*','/']),['+','-']),['&']),CMP);return cmp()}
function book(text){const cells=new Map();
for(const line of text.split('\n')){if(!line)continue;const[ref,s]=line.split('\t'),[c,r]=rc(ref),x={ref,c,r};
if(s[0]==='=')x.ast=parse(s.slice(1));else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;cells.set(r*32+c,x)}
const forms=[...cells.values()].filter((x)=>x.ast),circ=new Set(),kids=(n)=>n[0]==='b'?[n[2],n[3]]:n[0]==='u'?[n[2]]:n[0]==='%'?[n[1]]:n[0]==='f'?n[2]:[];
const nb=(n,out=new Set())=>{if(n[0]==='r')for(const g of forms)if(g.c>=n[1]&&g.r>=n[2]&&g.c<=n[3]&&g.r<=n[4])out.add(g);for(const k of kids(n))nb(k,out);return out};
for(const f of forms){const seen=new Set(),stack=[...nb(f.ast)];while(stack.length){const g=stack.pop();if(g===f){circ.add(f);break}if(!seen.has(g)){seen.add(g);stack.push(...nb(g.ast))}}}
function val(c,r){const x=cells.get(r*32+c);if(!x)return null;if(!x.ast)return x.v;if(circ.has(x))return E(CI);if(x.v===undefined){const v=ev(x.ast);x.v=v===null?0:v===undefined?E(VA):v}return x.v}
const NTX=/^\s*([+-]?\d+(?:\.\d+)?)\s*(%?)\s*$/;let m;
const toNum=(v)=>tn(v)?v:v===null?0:isE(v)?v:tb(v)?v?1:0:(m=NTX.exec(v))?m[2]==='%'?+m[1]/100:+m[1]:E(VA);
const toText=(v)=>ts(v)?v:v===null?'':isE(v)?v:tb(v)?v?'TRUE':'FALSE':''+Number(v.toPrecision(15));
const toBool=(v)=>tb(v)?v:isE(v)?v:v===null?false:tn(v)?v!==0:(m=v.toUpperCase())==='TRUE'?true:m==='FALSE'?false:E(VA);
const rank=(v)=>tn(v)?0:ts(v)?1:2,ad=(v,o)=>v===null?tn(o)?0:ts(o)?'':false:v;
function ord(a,b){if(a===null&&b===null)return 0;a=ad(a,b);b=ad(b,a);const ra=rank(a),rb=rank(b);if(ra!==rb)return ra<rb?-1:1;
if(ra===1){const x=a.toLowerCase(),y=b.toLowerCase();return x<y?-1:x>y?1:0}return a<b?-1:a>b?1:0}
const cellsOf=(n)=>{const out=[];for(let r=n[2];r<=n[4];r++)for(let c=n[1];c<=n[3];c++)out.push(val(c,r));return out};
function nums(args){const out=[];for(const a of args){if(a[0]==='r')for(const v of cellsOf(a)){if(isE(v))return v;if(tn(v))out.push(v)}else{const v=toNum(ev(a));if(isE(v))return v;out.push(v)}}return out}
function look(v,list,t){let f=-1;for(let k=0;k<list.length;k++){const x=list[k];if(x===null||isE(x)||rank(x)!==rank(v))continue;const o=ord(x,v),ok=t===0?o===0:t===1?o<=0:o>=0;if(ok){if(t===0)return k;f=k}else if(t!==0)break}return f}
function side(a,left){if(!cn(a,1,2))return E(VA);const t=toText(ev(a[0]));if(isE(t))return t;const n=a.length===2?wh(toNum(ev(a[1]))):1;if(isE(n))return n;if(n<0)return E(VA);return left?t.slice(0,n):n?t.slice(-n):''}
function part(a,k){if(!cn(a,1,1))return E(VA);const n=wh(toNum(ev(a[0])));if(isE(n))return n;if(n<61||n>2958465)return E(NU);const d=new Date((n-25569)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k]}
const ag=(a,g)=>{const xs=nums(a);return isE(xs)?xs:g(xs)},rq=(a)=>a[0]==='r'?a:null,mm=(a,f)=>ag(a,(xs)=>xs.length?f(...xs):0);
const vq=(a)=>{const v=ev(a[0]);if(isE(v))return v;if(v===null)return E(NA);const q=rq(a[1]);return q?[v,q]:E(VA)};
const F={SUM:(a)=>ag(a,(xs)=>fin(xs.reduce((s,x)=>s+x,0))),AVERAGE:(a)=>ag(a,(xs)=>xs.length?fin(xs.reduce((s,x)=>s+x,0)/xs.length):E(D0)),
MIN:(a)=>mm(a,M.min),MAX:(a)=>mm(a,M.max),
COUNT:(a)=>{let n=0;for(const x of a){if(x[0]==='r'){for(const v of cellsOf(x))if(tn(v))n++}else{const v=ev(x);if(tn(v)||tb(v)||ts(v)&&!isE(toNum(v)))n++}}return n},
IF:(a)=>{if(!cn(a,2,3))return E(VA);const c=toBool(ev(a[0]));return isE(c)?c:c?ev(a[1]):a.length===3?ev(a[2]):false},
VLOOKUP:(a)=>{if(!cn(a,3,4))return E(VA);const z=vq(a);if(isE(z))return z;const[v,q]=z,col=wh(toNum(ev(a[2])));if(isE(col))return col;
const ap=a.length===4?toBool(ev(a[3])):true;if(isE(ap))return ap;if(col<1||col>q[3]-q[1]+1)return col<1?E(VA):E(RF);
const k=look(v,cellsOf(['r',q[1],q[2],q[1],q[4]]),ap?1:0);return k<0?E(NA):val(q[1]+col-1,q[2]+k)},
INDEX:(a)=>{if(!cn(a,2,3))return E(VA);const q=rq(a[0]);if(!q)return E(VA);let row=wh(toNum(ev(a[1])));if(isE(row))return row;let col=1;
if(a.length===3){col=wh(toNum(ev(a[2])));if(isE(col))return col}else if(q[2]===q[4]&&q[3]>q[1]){col=row;row=1}
return row<1||col<1?E(VA):row>q[4]-q[2]+1||col>q[3]-q[1]+1?E(RF):val(q[1]+col-1,q[2]+row-1)},
MATCH:(a)=>{if(!cn(a,2,3))return E(VA);const z=vq(a);if(isE(z))return z;const[v,q]=z;let t=1;
if(a.length===3){t=wh(toNum(ev(a[2])));if(isE(t))return t;t=M.sign(t)}if(q[2]!==q[4]&&q[1]!==q[3])return E(NA);const k=look(v,cellsOf(q),t);return k<0?E(NA):k+1},
CONCAT:(a)=>{let s='';for(const x of a)for(const v of x[0]==='r'?cellsOf(x):[ev(x)]){const t=toText(v);if(isE(t))return t;s+=t}return s},
LEFT:(a)=>side(a,true),RIGHT:(a)=>side(a,false),
LEN:(a)=>{if(!cn(a,1,1))return E(VA);const t=toText(ev(a[0]));return isE(t)?t:t.length},
DATE:(a)=>{if(!cn(a,3,3))return E(VA);const p=[];for(const x of a){const v=wh(toNum(ev(x)));if(isE(v))return v;p.push(v)}
if(p[0]<1900||p[0]>9999)return E(NU);const s=Date.UTC(p[0],p[1]-1,p[2])/864e5+25569;return s>=61&&s<=2958465?s:E(NU)},
YEAR:(a)=>part(a,0),MONTH:(a)=>part(a,1),DAY:(a)=>part(a,2)};
function ev(n){switch(n[0]){case'l':return n[1];case'r':return n[5]?val(n[1],n[2]):E(VA);case'w':return E(NM);
case'u':{if(n[1]==='+')return ev(n[2]);const x=toNum(ev(n[2]));return isE(x)?x:x===0?0:-x}
case'%':{const x=toNum(ev(n[1]));return isE(x)?x:x/100}
case'f':return Object.hasOwn(F,n[1])?F[n[1]](n[2]):E(NM);
case'b':{const op=n[1],a=ev(n[2]),b=ev(n[3]);
if(op==='&'){const s=toText(a),t=isE(s)?s:toText(b);return isE(t)?t:s+t}
if(CMP.includes(op)){if(isE(a))return a;if(isE(b))return b;const o=ord(a,b);return[o===0,o!==0,o<0,o>0,o<=0,o>=0][CMP.indexOf(op)]}
const x=toNum(a);if(isE(x))return x;const y=toNum(b);if(isE(y))return y;
if(op==='+'||op==='-'||op==='*')return fin(op==='+'?x+y:op==='-'?x-y:x*y);
if(op==='/')return y===0?E(D0):fin(x/y);if(x===0&&y===0)return E(NU);if(x===0&&y<0)return E(D0);
return fin(M.pow(x,y))}}}
const fmt=(v)=>isE(v)?v.e:tb(v)?v?'TRUE':'FALSE':ts(v)?JSON.stringify(v):v===null?'0':''+v;
return forms.map((x)=>`${x.ref}\t${fmt(val(x.c,x.r))}\n`).join('')}
for(const id of readdirSync(I)){mkdirSync(join(O,id),{recursive:true});writeFileSync(join(O,id,'values.txt'),book(readFileSync(join(I,id,'workbook.txt'),'utf8')))}
