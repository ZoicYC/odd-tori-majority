#set document(title: "双奇数环面网格的多数 C 着色数", author: "ZoicYC (repository maintainer)", date: datetime(year: 2026, month: 12, day: 12))
#let ink = rgb("#152C43")
#let teal = rgb("#006c67")
#let mist = rgb("#E8F5F2")
#let rust = rgb("#a34422")
#let tint = rgb("#FBEAD9")
#let muted = rgb("#4a6071")
#let hair = rgb("#B6C9CF")
#let sans = ("Arial", "Microsoft YaHei")
#let body = ("Libertinus Serif", "Microsoft YaHei")
#set text(font: body, size: 12.1pt, fill: ink, lang: "zh")
#set par(justify: true, leading: 0.79em, spacing: 1em)
#set page(paper: "a4", margin: (x: 20.5mm, top: 22mm, bottom: 21mm),
  header: [
    #set text(font: sans, size: 9pt, fill: muted)
    #text(fill: teal, weight: "bold")[组合数学　 /　图的划分] #h(1fr) 双奇数环面网格 · 多数 C 着色
    #v(-2pt)
    #line(length: 100%, stroke: 0.55pt + hair)
  ],
  footer: [
    #line(length: 100%, stroke: 0.55pt + hair)
    #v(-2pt)
    #set text(font: sans, fill: muted, size: 8.7pt)
    预印本 v1.0.0　·　2026 年 12 月 12 日　·　未经同行评审 #h(1fr) #context counter(page).display("1 / 1", both: true)
  ])
#show link: it => text(fill: teal, it)
#show math.equation.where(block: true): set block(above: 0.74em, below: 0.8em)
#let head(s, t) = {
  block(above: 0pt, below: 14pt)[#text(size: 19pt, font: sans, weight: "bold")[#text(fill: teal)[#s]　#t]]
}
#let sub(t) = block(above: 13pt, below: 6pt)[#text(font: sans, size: 14pt, weight: "bold", fill: teal)[#t]]
#let note(t, bg: mist, trim: teal) = block(width: 100%, fill: bg, inset: (x: 11pt,y: 9pt), stroke: (left: 2.4pt + trim), above: 9pt, below: 10pt)[#t]
#let cap(t) = block(above: 5pt, below: 5pt)[#set text(size: 10pt,fill:muted); #t]
#let ref1 = "https://arxiv.org/pdf/2608.27669v1#page=23"
#let ref2 = "https://arxiv.org/pdf/2608.27669v2#page=20"
#let ref3 = "https://arxiv.org/pdf/2609.31674v1#page=10"
#let ref4 = "https://holzman.technion.ac.il/files/2012/09/indcubesejc.pdf#page=8"
#let ref5 = "https://arxiv.org/pdf/2604.20752v1#page=2"
#let values = csv("../torus27.csv").map(r => r.map(x=>int(x)))
#let board(data, size, fs, special) = {
  let n = data.len()
  let val(i,j) = data.at(calc.rem(i+n,n)).at(calc.rem(j+n,n))
  let edge(a,b) = if a == b { 0.22pt + rgb("#c3d4d7") } else { 0.83pt + rgb("#395466") }
  table(
    columns: (size,) * n, rows: (size,) * n, inset:0pt, align: center+horizon,
    stroke: (x,y) => {
      let a=val(y,x)
      (left: edge(a,val(y,x - 1)), right: edge(a,val(y,x+1)),
       top: edge(a,val(y - 1,x)), bottom: edge(a,val(y+1,x)))
    },
    fill: (x,y) => {
      let a=val(y,x)
      if special(a) {tint} else if calc.even(a) {mist} else {rgb("#f5f8fb")}
    },
    ..data.flatten().map(a => text(font: sans, size: fs, weight: if special(a) {"bold"} else {"regular"}, fill: if special(a) {rust} else {ink},
        if n == 9 {if a == -1 {"●"} else {str.from-unicode(65+a)}} else {str(a)}))
  )
}
#let macro = range(9).map(i => range(9).map(j => {
  let d=calc.rem(j+18 - 2*i,9)
  let prev=if calc.rem(d,4) in (1,2) {1} else {0}
  if d == 0 {-1} else {2*calc.rem(i+9 - prev,9) + calc.floor((d+2*prev)/5)}
}))

#let repo="https://github.com/ZoicYC/odd-tori-majority"
#align(center)[
  #text(size:22.8pt, font:sans,weight:"bold")[双奇数环面网格的多数 C 着色数]\
  #text(size:12pt,fill:muted)[Exact majority $C$-colourings of odd toroidal grids]\
  #text(size:10.4pt,fill:muted)[仓库维护者：#link("https://github.com/ZoicYC")[ZoicYC]　·　中文本　·　2026 年 12 月 12 日]
]
#block(inset:(x:10pt))[
  #set text(size:11pt)
  *摘要　* 本文确定两个长度均至少为 5 的奇圈的笛卡尔积中满足多数条件的最大色类数。证明的关键是同时计算一个色类在多少行、多少列中占奇数个顶点。所得上界由较小环面上的正方形装填达到。短边为 27 时，最优值首次超过旧猜想的预测。另对一族正方形环面给出全部最优划分的计数。主定理的上下界已用 Lean 4 形式化；计数定理另有数学证明。
]
#cap[*关键词*　多数 C 着色；防御联盟；图的笛卡尔积；正方形装填　　*MSC 2020*　05C15，05C76]

#sub[1　问题与主定理]
在 $m$ 行、$n$ 列的网格上，分别接合左右边界和上下边界，得到环面网格 $T_(m,n)=C_m square C_n$，其中 $m,n>=3$，$square$ 表示图的笛卡尔积。每格对应一个顶点，与上、下、左、右四个顶点相邻。#link(ref5)[多数 C 着色]要求每个顶点至少有两个同色邻居。不要求色类连通，也不要求支配色类之外的顶点。

用 $M(m,n)$ 表示最多能划出的非空色类数。若每一类都至少漏掉一行且至少漏掉一列，则称该划分为*局部划分*，其最大类数记为 $M_("loc") (m,n)$。所漏的行、列可因色类而异。

#note[
  *定理 1　* 设 $5<=m<=n$ 且 $m,n$ 均为奇数。记 $B=frac((m-1)(n-1),4)$，$q=floor((m-3)/12)$。则
  #text(size:13pt)[$ M(m,n)=B+max {1,q}, quad M_("loc") (m,n)=B+q. $]
]

#sub[研究背景]
在四正则图上，这个最大值也等于防御 0 联盟划分数。Lu 指出，Lachniet 早在 2007 年就提出了环面上的相关问题。Bujtás 等人在#link(ref1)[预印本第一版第 23 页猜想 4]中预测，若两边至少为 6 且至少一边为奇数，则环面上的答案为 $floor(m/2) floor(n/2)+1$。#link(ref2)[第二版]已删去该猜想。#link(ref3)[Lu 的定理 3 及第 6、7 节]处理了一奇一偶和部分双奇数情形。圆柱上的反例也是已有结果，本文只讨论环面。

在旧猜想的双奇数范围内，短边不超过 25 时预测正确。短边到 27 时首次少算一类，以后每增加 12 就再少算一类，误差没有上界。例如：
#align(center)[
 #set text(size:10.6pt)
 #table(columns:(1.35fr,1fr,1fr,1fr),align:center,inset:(x:5pt,y:4pt),stroke:(x:none,y:0.48pt+hair),
  fill:(x,y)=>if y==0 {mist} else {none},
  [*尺寸*],[*旧预测*],[*最优值*],[*差额*],
  [$25 times 25$],[145],[145],[0],
  [$27 times 27$],[170],[*171*],[1],
  [$27 times 35$],[222],[*223*],[1],
  [$39 times 39$],[362],[*364*],[2])
]
#pagebreak()
#head("2.1", [奇偶计数与平面引理])
对有限格点集 $S$，令 $r(S)$ 为其中含奇数个点的行数，$c(S)$ 为含奇数个点的列数。空行、空列不计。定义
$ D(S)=|S|-r(S)-c(S). $
如果 $A,B$ 不相交，则 $D(A union B)>=D(A)+D(B)$，因为两组都在同一行占奇数个点时，合并后该行占偶数个点；列同理。另一个事实是：连通的 $s$ 个点共占至多 $s+1$ 条行、列。按生成树依次添加点，第一个点占两条线，此后每次至多新增一条。因此连通集总有 $D>=-1$。

#note[
  *引理 1（平面奇偶不等式）*　普通方格纸上，设非空有限集 $S$ 连通，每点在 $S$ 中至少有两个正交邻居。则 $D(S)>=4$，唯一例外是填满的 $3 times 3$ 正方形，此时 $D=3$。所以总有
  $ 4 <= |S|-2/3 r(S)-c(S). $
]

*证明。* 对 $s=|S|$ 作强归纳。分两种情况。

#sub[情况一　没有只含一个点的行或列]
设 $S$ 占了 $h$ 行、$w$ 列。每条非空线至少有两点，奇数线至少有三点，因此
$ s >= 2h+r, quad s >= 2w+c, quad h,w>=2. $
若 $h=2$，每条非空列恰有两点，故 $c=0$，$D=s-r>=4$。$w=2$ 同理。若 $h,w>=3$，则
$ D>=2h-c>=2h-w, quad D>=2w-r>=2w-h. $
相加得 $2D>=h+w>=6$。若 $D<4$，只能是 $D=3$，且每步都取等，故 $h=w=r=c=3$。三行三列各占三点，九格全满。连通性迫使行与列各自连续。

#let sketch(h,w,special: false) = table(
  columns: (3.8mm,) * w, rows: (3.8mm,) * h, inset: 0pt,
  stroke: 0.45pt + white, fill: if special {rust} else {teal},
  ..range(h*w).map(_=>[]))
#block(above:9pt,below:10pt,fill:rgb("#f5f8f8"),width:100%,inset:7pt)[
  #set text(size:10.5pt)
  #grid(columns:(auto,1fr,auto,1fr,auto,1fr),column-gutter:7pt,align:horizon,
    sketch(2,2),[$r=c=0$\ $D=4$],
    sketch(3,2),[$r=0, c=2$\ $D=4$],
    sketch(3,3,special:true),[$r=c=3$\ #text(fill:rust)[$D=3$]])
]

#sub[情况二　有一行只含一个点 $v$，列的情形对称]
$v$ 必须同时接通上方与下方。删掉它，恰好得到上、下两个连通部分，两部分各有一条边通向 $v$。这是因为上下两侧在平面内无边相连，而原集合连通，$v$ 在每侧又都只有一个邻居。若其中一边有 $a$ 个点，则其内部度数和至少为 $2a-1$，又是偶数，故内部至少有 $a$ 条边，必含环。

让 $P$ 从 $v$ 开始。分别把两边当前度数小于 2 的点逐个移入 $P$，直到两边都不能再删。每个移入的点必与 $P$ 相邻，因为它在原集合内至少有两个邻居。两边的环始终保留，删叶也不破坏剩余部分的连通性。故留下两个非空、连通、最小度至少为 2 的集合 $A,B$，且 $P$ 连通。由归纳假设，
$ D(S)>=D(A)+D(B)+D(P)>=3+3-1=5. $
例外正方形有 $r=3$，给 $D$ 加上 $r/3$ 后也恰好达到 4。 #h(1fr) $square$
#pagebreak()
#head("2.2", [定理 1 的上界])
取一个用色数最大的方案，记组数为 $K$。若一个组不连通，把各连通分量分成不同组并不损失任何同组邻居，还能增加组数。所以最优方案的每一组都连通。对额外要求漏行漏列的版本，同一论证也成立。

#sub[每一组都至少漏掉一行和一列]
对每组 $S$，沿它没碰到的行和列分别剪开环面。对这组而言，原有邻接关系全都保留，行列计数也不变，所以引理 1 适用。不同组可以各选各的切口。

每行共有 $n$ 个点，是奇数。这一行中至少有一组占奇数个点，故 $sum_S r(S)>=m$。同理 $sum_S c(S)>=n$。将引理逐组相加：
$ 4K <= m n-2/3 m-n = 4B + (m-3)/3. $
故 $K<=B+floor((m-3)/12)=B+q$。第 4 页的分带构造将达到这个上界。

#sub[有一组碰到所有行或所有列]
交换坐标后，可以设一组 $S$ 碰到全部 $m$ 行。此处的论证不依赖 $m<=n$。若它还碰到 $w$ 列，由连通集的行列总数界得 $|S|>=m+w-1$。因为 $c(S)<=w$，
$ |S|-c(S)>=m-1. $

记第 $j$ 列为 $L_j$。其余每一组 $U$ 都不可能占满任何一整行。这里用到下述列计数界，它是 Lu 引理 11 的一个变体。\
*引理 2（列计数界）*　设 $m>=5$、$n>=4$，非空色类 $U$ 满足多数条件且不占满任何一行，则
$ |U|-c(U)=2 sum_j floor(frac(abs(U ∩ L_j),2))>=4. $

*引理 2 的证明。* 若 $|U|-c(U)<4$，则除了至多一列外，每列至多一个点；唯一可能的例外列也至多三个点。有例外时选此列为特殊列，否则任选一列。特殊列之外的任一点都没有同组纵邻居，必须左右两邻都同组。沿该行朝两个方向推进直到特殊列，整行都会同组，矛盾。若该组只在特殊列内，至多三个点在长为 $m>=5$ 的圈上也不可能都有两个同组邻居。#h(1fr) $square$

把所有组相加（包括 $S$），仍用 $sum_U c(U)>=n$，得
$ (m-1)+4(K-1) <= m n-n, quad K<=B+1. $

#note[
  两种情况覆盖了所有最优划分。与第 4 页的两种构造合并，得到 $M=B+max{1,q}$。代入 $m=n=27$，有 $B=169$，$q=2$。能构造出 171 组，且 172 组不可能。
]
#cap[其余尺寸　每组的诱导子图必含环。若短边为 3，把沿此方向的每个三角形单独成组，达到面积除以 3。两边都为偶数时，最小度至少为 2 迫使组内有环，且图无三角形，故每组至少四点，四格方块铺满即可。一奇一偶且奇数边 $m>=5$ 时，答案为 $frac((m-1)n,4)+1$：无整行同色时逐组用上面的列不等式；有整行同色时，其余组各至少四点。取一整行，余下铺四格方块即达界。]

#pagebreak()
#head("3", [定理 1 的达界构造])
#sub[3.1　首个超出旧预测的正方形环面]
把连续三行并为一行带，连续三列并为一列带，得到 $9 times 9$ 的粗网格。粗网格的每个格子代表原网格中的 $3 times 3$ 块。下图要把两侧及上下边分别接起来读。

#grid(columns:(auto,1fr),column-gutter:14pt,align:horizon,
  [#board(macro,8mm,11pt,a=>a == -1)],
  [
    #set par(leading:0.65em)
    #text(fill:rust,weight:"bold")[●　九个独立块]\
    每个圆点所占的 $3 times 3$ 块单独成组。圆点在每行向右移动两格，九行恰好遍历九列。

    #text(fill:teal,weight:"bold")[A 至 R　十八个大块]\
    每个字母占粗网格的 $2 times 2$ 方块，对应原图的  #box[$6 times 6$] 方块。再把它切成九个 #box[$2 times 2$] 小方块，每块单独成组。

    每个格子在组内至少有一个横邻居和一个纵邻居。组数为
    $ 9 + 18 dot 9 = bold(171). $
  ]
)
#cap[图 1　字母只标出待分割的大块，不是最终的组号。附录 A 给出全部 729 个格子的组号。]

#sub[3.2　任意双奇数尺寸的构造]
记 $B=frac((m-1)(n-1),4)$，$q=floor((m-3)/12)$，$k=4q+1$。有 $3k<=m<=n$。把行与列分别切成 $k$ 个连续奇数带，每带宽度至少为 3：先都取 3，再把剩下的偶数加到第一带。带号按模 $k$ 运算。

在粗网格第 $i$ 行标出第 $2i$ 列。每个 $i$ 及每个 $0<=t<q$，用一个 $2 times 2$ 方块盖住行 $i,i+1$ 和列 #box[$2i+4t+3, 2i+4t+4$]。固定第 $i$ 行看，相对于标记位置，来自上一行的块盖住 #box[$4t+1,4t+2$]，本行起始的块盖住 #box[$4t+3,4t+4$]。它们恰好将偏移 $1$ 到 $4q$ 各盖一次。

粗方块展开后两边均为偶数，全部切成 $2 times 2$ 小块。每个标记格展开为奇数边矩形 #box[$h times w$]，沿每个方向切成一个 3 和若干个 2，再取直积。所得各块均合格，且标记矩形内组数为 $frac((h-1)(w-1),4)$。每个带恰好含一个标记，因为 $k$ 为奇数。因此总组数 $K$ 满足
$ 4K=m n-sum_("标记格") (h+w-1)=m n-m-n+k=4(B+q). $

这给出每组都漏行漏列的构造，包括 $q=0$ 时的单个标记格。另用已有的十字构造：将一整行与一整列的并集涂成一色，余下区域切成 $2 times 2$ 小块，得到 $B+1$ 色。两种构造取较大者即得定理 1。#h(1fr) $square$

#cap[构造耗时　求组数只需代入公式；从分带到填完全部格子只需 $O(m n)$ 次操作，与输出整张表所需的数量级相同。]

#pagebreak()
#head("4.1", [最优划分的结构与压缩])
#note[
  *定理 2　* 固定格子坐标，只忽略色类名称。令 $q>=2$、$k=4q+1$、$N=3k$。在 $T_(N,N)$ 上，最优划分恰有
  $ 18 k tau(q) $
  种，$tau(q)$ 为 $q$ 的正因数个数。特别地，$27 times 27$ 环面有 *324 种*最优划分。平移、旋转、镜像后的划分若与原划分不同，仍分别计数。
]

#sub[引理 3　刚性与压缩]
按定理 2 的假设，每个最优划分只含两种方块。选定横纵两方向各三种相位中的一种后，最优划分与如下装填一一对应：用 $2 times 2$ 方块装填 $k times k$ 粗环面，每行每列恰好剩一格。

*证明。* 因为 $q>=2$，碰到全部行或列的情形最多只有 $B+1$ 组，达不到最优。又因 $N=12q+3$，局部情形的上界没有舍入损失。所有求和不等式都要取等，故每一行、每一列恰有一个色类占奇数个顶点，且每一类都满足 $D+r/3=4$。交换两个方向不改变界，故还有 $D+c/3=4$。

若 $D>=4$，必有 $D=4$ 且 $r=c=0$，色类恰含四点。剪开后四点必须构成格点平面中的四圈，即 $2 times 2$ 方块。其余色类由引理 1 只能是完整的 $3 times 3$ 方块。因此每条细行、细列都恰遇到一个大方块。

这些大方块的行投影把行圈划成连续三元组，列投影同理。每一方向上，三元组的起点模 3 恰有三种相位。固定相位，每个大方块在粗网格上恰好对应一个未填格，称为“孔”。各行孔的列号构成一个排列。

#sub[压缩不会丢失任何铺法]
每条细行删去大方块后，剩下一条长度为偶数的顶点序列。从端点开始配对，相邻配对方式唯一。同一行带的三行恰好有相同的配对。每个非孔粗格的宽度为 3，故每条经过它的细行恰有一对向外跨界。孔后的第一个粗格向右跨，第二个向左跨，依次交替。于是得到了粗行上的强制配对。纵向同理。

取一个非孔粗格中横、纵两方向都跨界的角点。含该点的细 $2 times 2$ 方块恰好跨过四个粗格，均非孔。它的对边迫使另一粗行使用相同的横向配对，另一粗列使用相同的纵向配对。因此两种配对把全部非孔格恰好拼成粗 $2 times 2$ 方块。

反过来，每个粗方块展开为 $6 times 6$，再切成九个小方块。这种展开因细行、细列的配对已经确定而唯一，类数为 $k+9k(k-1)/4=B+q$。投影又唯一确定两个相位，故没有重计。#h(1fr) $square$

#pagebreak()
#head("4.2", [孔的位置与最优划分计数])
#note[
  *引理 4（粗环面装填）*　设 $k=4q+1$，$q>=1$。每行每列恰留一孔的 $2 times 2$ 方块装填中，第 $i$ 行的孔列号恰好具有下式：
  $ p_i equiv b plus.minus 2 d i quad ("mod " k), quad d>0, quad d ∣ q. $
  其中 $b$ 是模 $k$ 的任意剩余类；每个孔序列都唯一决定一种装填。
]

这就是 Baumert 等人的经典分类在此问题中的形式，见#link(ref4)[Bohman、Holzman 与 Natarajan 的引理 9]。每个粗方块取右下角即可得到两个 $k$ 圈强积的独立集；行奇偶性保证其大小 $k(k-1)/4$ 已经最大。以下用相邻配对直接证明引理，无需引用其证明。

*证明。* 每行从孔的下一列起按列号递增顺序读出 $2q$ 个强制配对。每一对如果与上一行拼成方块，记作 $U$；与下一行拼成方块，记作 $D$。第 $i$ 行的字串为 $W_i$。若其中有 $a_i$ 个 $D$，则 $a_(i-1)+a_i=2q$，由 $k$ 为奇数可知每行恰有 $q$ 个 $U$ 和 $q$ 个 $D$。

相邻两孔不同，沿圈的两个方向距离中恰有一个是偶数。若递增方向的距离是偶数，称为正步。平移列号，使正步的两孔分别在 0 和 $2e_i$。在弧段 $0,...,2e_i$ 上，两行的配对分别是
$ (1,2),...,(2e_i-1,2e_i) quad "和" quad (0,1),...,(2e_i-2,2e_i-1). $
这段弧上，两行没有共同的配对。因此 $W_i$ 必以 $e_i$ 个 $U$ 开头，$W_(i+1)$ 以 $e_i$ 个 $D$ 结尾。镜像可知，负步的起始行必须以 $U$ 结尾。故正步之后不能是负步。由循环性，必要时再取镜像，可设每一步都是正步。

在其余弧段，两行配对位置相同。若上行标 $D$，下行就标 $U$；若上行标 $U$，下行便只能标 $D$。用上横线表示互换 $U,D$，则
$ W_i=U^(e_i) V_i, quad W_(i+1)=overline(V_i)D^(e_i). $
每行都以 $U$ 开头、以 $D$ 结尾，且两字母各有 $q$ 个。故 $V_i$ 非空，首尾都是 $D$：末字母与 $W_i$ 相同，首字母若为 $U$ 则 $W_(i+1)$ 反而以 $D$ 开头。于是 $e_i$ 正好是首段连续同字母的长度，各段长度组成的列表每走一行就循环左移一位。

设每行有 $r$ 段。走 $r$ 步后列表复原，所经历的首段长度之和为 $2q$。因此
$ e_(i+r)=e_i, quad p_(i+r) equiv p_i+4q equiv p_i-1 quad ("mod " k). $
孔列号是排列，所以反复将行号增加 $r$，等价于让孔列号每次减 1，必遍历全部行。故各 $e_i$ 相等，设为 $d$。所有段长均为 $d$，由 $U$ 总数得 $d ∣ q$。

反之令 $s=2d$，取 $p_i=b+s i$。由于 $gcd(s,k)=1$，孔列号确为排列。每行中相对孔的偏移 $1,...,4q$ 每 $2s$ 个分为一段，各段后半的 $s$ 格恰与下一行对应的前半段对齐。按宽 2 切开即可，负斜率取镜像。配对唯一，引理得证。#h(1fr) $square$

*定理 2 的证明。* 因 $2d<=2q<k/2$，正负斜率彼此不同。相位、截距和斜率的选择数之积为 $3^2 dot k dot 2 tau(q)$。当 $k=9$ 时，斜率为 $2,4,5,7$，共 $9 dot 9 dot 4=324$ 种。#h(1fr) $square$

#pagebreak()
#head("5", [稳定存位、复核范围与文献])
#sub[命题 1　按组复制的稳定编码]
在#link("https://arxiv.org/abs/1711.10920")[二元多数规则元胞自动机]中，每个格子按四邻居多数同步更新，平票保持原值。给每组分配一个独立比特，复制到组内的每个格子。所有消息都可区分且更新后保持不变，当且仅当每个标签都被使用、每格至少有两个同组邻居。因此该编码方式可保存的最大独立比特数就是 $M(m,n)$。

*证明。* 若某个标签没有出现，改变该位不影响编码结果；若每个标签出现，则可从任一对应格子读回该位。两个同组邻居足以阻止翻转。反过来，若某格只有零或一个同组邻居，给它所在组赋 1，其余组全赋 0，该格下一步就会翻转。#h(1fr) $square$

在 $27 times 27$ 环面上，分带构造比十字构造多存一位，可区分的稳定消息由 $2^170$ 增至 $2^171$。这不是所有固定状态的总数，也不表示任意错误都能被纠正。

#sub[形式化与计算复核]
#block[
 #set text(size:10.9pt)
 #raw("OddTori.lean") 用 Lean 4.36.0 标准库证明了定理 1、命题 1 和 $M(27,27)=171$。#raw("Specification.lean") 以二维数组、模运算和四个相等性指示量重新定义条件，并证明与形式化主定理一致。这是对命题含义的核查，并非第二套独立的上界证明。

 定理 2 未用 Lean 形式化。固定两个相位与首行孔后，直接在 $27 times 27$ 细网格检查 $8!$ 种排列，只有四种满足配对条件。

 另一种检验直接记录跨越每条粗行分界线的方块所覆盖的 $q$ 对相邻列。相邻记录所占的列互不相交是充要条件，未覆盖部分由行列奇偶性保证每行每列恰有一孔。以这种相容性为邻接关系，记邻接矩阵为 $A$。固定起始行后，装填数为闭游走数 $"tr"(A^k)$。当 $k=9$ 时，共 27 个状态，矩阵的九次幂的迹为 36，乘以九种相位选择也得到 324。上述数学证明不依赖有限检验。
]

#sub[参考文献]
#block[
 #set text(size:9.9pt)
 #set par(leading:0.55em,spacing:0.7em)
 \[1\] Cs. Bujtás, M. Dettlaff, H. Furmańczyk, A. Laskowska. #link(ref5)[Majority C-coloring of graphs]. arXiv:2604.20752v1 (2026).

 \[2\] I. G. Yero, S. Bermudo, J. A. Rodríguez-Velázquez, J. M. Sigarreta. #link("https://doi.org/10.1007/s10114-011-9075-1")[Partitioning a graph into defensive $k$-alliances]. Acta Math. Sin. (Engl. Ser.) 27 (2011), 73–82.

 \[3\] Z. Lu. #link(ref3)[Exact majority C-colourings of balanced Hamming graphs and grids]. arXiv:2609.31674v1 (2026).

 \[4\] J. Lachniet. #link("https://dc.etsu.edu/etd/2080/")[Alliance Partitions in Graphs]. East Tennessee State University, 2007. 研究史据文献 3 第 2 页。

 \[5\] Cs. Bujtás, M. Dettlaff, H. Furmańczyk, A. Laskowska. #link(ref1)[Majority C-coloring in Cartesian products]. arXiv:2608.27669v1 (2026), Conjecture 4.

 \[6\] 同题，增列 Zs. Tuza，#link(ref2)[arXiv:2608.27669v2]，2026 年 9 月 17 日。

 \[7\] L. D. Baumert et al. A combinatorial packing problem. SIAM–AMS Proceedings 4 (1971), 97–108.

 \[8\] T. Bohman, R. Holzman, V. Natarajan. #link("https://doi.org/10.37236/2598")[On the independence numbers of the cubes of odd cycles]. Electron. J. Combin. 20(3) (2013), P10, Lemma 9.

 \[9\] B. Gärtner, A. N. Zehmakan. #link("https://arxiv.org/abs/1711.10920")[(Biased) Majority Rule Cellular Automata]. arXiv:1711.10920v1 (2017).
]

#pagebreak()

#set text(size:11pt)
#head("附录 A", [逐格编号的 171 色构造])
每格的数字是组号，范围为 0 至 170。相同数字表示同一组；底色只帮助辨认形状。橙色的九组各有九个点，其他 162 组各有四个点。边界处须接回对边。
#v(6pt)
#align(center)[#board(values, 6.02mm, 7.15pt, a=>calc.rem(a,19)==0)]
#v(5pt)
#cap[图 2　同组邻居数为 2、3、4 的点分别有 684、36、9 个，共 729 个。粗线标出组界。]
#sub[数据与复核命令]
#block[
 #set text(size:10.8pt)
 运行 #raw("python torus.py --check torus27.csv") 逐格核对本表。运行 #raw("python verify.py") 编译两份 Lean 文件并执行有限计算。浏览器打开 #raw("torus.html") 可切换 324 种划分、对比十字构造、逐组翻转比特和导出表格。

 *披露。* 本文的数学推导、文稿与代码由 OpenAI Codex 生成和复核。署名标识公开仓库维护者。预印本未经同行评审，文献检索不构成绝对首创性证明。\
 *源稿和数据。* #link(repo)[github.com/ZoicYC/odd-tori-majority]　·　v1.0.0
]
