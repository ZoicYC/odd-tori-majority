'use strict';
const fs=require('node:fs'), path=require('node:path'),crypto=require('node:crypto'),assert=require('node:assert/strict');
const root=__dirname, source=fs.readFileSync(path.join(root,'torus.html'),'utf8');
const engine=source.split('<script id="math">')[1].split('</script>')[0];
const {makeLayout,simulate}=new Function(engine+'\nreturn {makeLayout,simulate}')();
const digest=x=>crypto.createHash('sha256').update(x).digest('hex');
function canonical(z) {
  const mp=new Map(),out=Buffer.alloc(2*z.m*z.n);
  let i=0;
  for(const row of z.g)for(const val of row){
    if(!mp.has(val))mp.set(val,mp.size);
    out.writeUInt16LE(mp.get(val),2*i++);
  }
  assert.equal(mp.size,z.K);
  return digest(out);
}
const csv=fs.readFileSync(path.join(root,'torus27.csv'),'utf8').trim().split(/\r?\n/).map(x=>x.split(',').map(Number));
assert.deepEqual(makeLayout(27,27).g,csv);
console.log('Default board equals torus27.csv.');
let count=0, cells=0, alts=0;
for(let m=5;m<=81;m+=2){
  for(let n=5;n<=81;n+=2){
    const z=makeLayout(m,n),cross=makeLayout(m,n,0,true);
    assert.equal(cross.K,z.B+1);
    assert.equal(cross.sizes[0],m+n-1);
    assert.equal(cross.K<=z.K,true);
    const word=Array.from({length:z.K},(_,i)=>+(i*3929%109<45));
    assert.equal(simulate(z,word),0);
    count++;cells+=m*n;
    if(z.total===1)continue;
    const distinct=new Set();
    for(let i=0;i<z.total;i++){
      const p=makeLayout(m,n,i);
      assert.equal(p.serial,i);
      assert.deepEqual(p.hist,z.hist);
      assert.equal(p.sizes.filter(x=>x===9).length,z.k);
      distinct.add(canonical(p));
    }
    assert.equal(z.total,distinct.size);
    if(m===27) {
      assert.equal(distinct.size,324);
      // The fine-grid enumeration in checks/packing.py yields the same set.
      const catalog=digest([...distinct].sort().join('\n'));
      assert.equal(catalog,'84e1c576a3c40f384cea20c7f5049bbddf8e849f011286ee855981792e229132');
      console.log('27x27 catalogue SHA-256:',catalog);
    }
    console.log(m+' x '+n+' -> '+distinct.size+' distinct partitions after canonical relabelling, all feasible.');
    alts+=z.total;
  }
}
assert.equal(count,1521);assert.equal(alts,4266);
console.log('Pass: '+count+' default grids and the matching cross constructions; '+cells+' vertices; '+alts+' listed optimal partitions at the five jump squares.');
console.log('SHA-256 torus.html '+digest(source));
