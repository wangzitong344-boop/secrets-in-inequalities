# 定理、引理与附题

以下内容作为逐题索引的补充。同一题的几个分支可能有不同定理，附题不再计入 246 道编号题。

| 原书页 | 位置 | 声明 |
|---|---|---|
|3–5|定理 1，普通及加权 AM–GM|BookE.amgm、BookE.weighted|
|4–5|案例 1，非负数分式与取等条件|BookA.nesbitt3、nesbitt4、nesbitt4_eq|
|11–12|例 1.1.15 加强式、猜想和五项估计|BookA.ex15_strong、BookI.ex15_conjecture、ExtraB12.ex15_step|
|14|例 1.2.3 变式与原印反例|BookB.ex123_note、Checks.p14|
|17–18|定理 2、等号与推论|BookE.cs、cs_eq、lagrange、BookG.schwarz、plane_triangle|
|21|例 2.1.5 一般形式|ExtraB12.ex215_general|
|27|定理 3 与取等条件|BookE.holder、ExtraB12.holder_eq|
|33|定理 4，同序情形，逆序时对第二列取负|VolOneA.cheby|
|44|定理 5，二阶导数非负推出凸性|Additional.second_derivative|
|45|定理 6、中点引理|BookE.equal_jensen、BookJ.midpoint_jensen|
|46|定理 7、几何平均引理、两点到多点、调和平均|BookE.jensen、BookJ.geom_mean、BookJ.weighted_from_two、BookJ.harmonic|
|46|例 4.1.1 原题反例|BookE.jensen_example_false、BookH.strict_product|
|57|定理 8|VolOneA.abel|
|62|定理 9|Additional.rearrangement|
|68|例 6.1.1 附题，正根存在与唯一|Means.root611、PartB.ex611_note、PartB.ex611_unique|
|78|Newton、Maclaurin 一般式|Means.newton、Means.maclaurin。d 用有序无重复抽取的乘积平均表示，分子、分母各多一个 k!，比值不变。|
|86–87|定理 10、11 与指数变式|VolOneA.schur10、PartB8.schur11、VolOneA.schur11_nonpos、VolOneA.schur11_even|
|89|对称多项式基本定理|VolOneA.elementary_symmetric|
|101|原上界 4 的反例|Checks.p101|
|194|第 95 题通分变形与多项式展开|Expansion.rearrangement、Expansion.p194|
|199–200|第 99 题附加正下界时的反例|Checks.p199|

## 第九章原印 109–167 页附题核对

页码按原印本。下列源文件中的证明核对修订后的数学结论。另证只列对应主命题，未逐行模拟原书推导。省略命名空间的 ExtraA 系列定理均在 VolOneA 中。

|原印页|所附题号|核对范围|Lean 文件及定理|
|---|---|---|---|
|110|1|三条分式不等式、乘积式。另以 (1,1,0) 同时否定原印第三式和乘积式|ExtraA9.lean 中 p1101_note、p1103_note、p1104_note、p110_counterexamples。ExtraA92.lean 中 p1102_note|
|114|8|对称分离法是同题另证|PartC.lean 中 q8|
|118–119|16|一般 n 的最佳常数，令 m=n−2。m≤12 时取 x=1/2，m>12 时取唯一根|ExtraA97.lean 中 Note118.small、large、reduce、attain（以最大两项及剩余 m 项表示原数列）|
|119|16|四元六项倒数和|ExtraA96.lean 中 p119_note|
|122|20|四元循环根式|ExtraA99.lean 中 p122_1_note|
|122|21|三元倒数和再加总和的倒数|ExtraA92.lean 中 p122_2_note|
|124–125|25|另证、九元例及一般 n≥3 式|PartC.lean 中 q25。ExtraA95.lean 中 p125_nine、p125_note|
|127|28|三元附题|ExtraA92.lean 中 p127_note|
|128|30|四元含参一般式|ExtraA94.lean 中 p128_note|
|133|36|三元和为 2 的附题|ExtraA92.lean 中 p133_note|
|137|43|同条件下的附题|ExtraA93.lean 中 p137_note|
|139|45|杂志刊出的附题|ExtraA9.lean 中 p139_note|
|144|51|实数域加强式|ExtraA91.lean 中 p144_note|
|145|52|Cauchy 求反附题|ExtraA9.lean 中 p145_note|
|146|53|含最小值的附题|ExtraA91.lean 中 p146_note|
|149|56|三元附题|ExtraA9.lean 中 p149_note|
|155|63|三元附题，分母均正|ExtraA9.lean 中 p155_note|
|158–159|67|三元四次根式|ExtraA.lean 中 q67_note|
|159|67|四元四次根式|ExtraA98.lean 中 p159_note|
|160|68|两条附题|ExtraA.lean 中 q68_note1、q68_note2|
|162|70|引用例 6.2.4|PartB.lean 中 ex624|
|164–165|73|最大指数 K/2，其中 K=ln(3)/(ln(3)−ln(2))|Power85.lean 中 Power85.p164_note|

## 第 9 章第 168–201 页附题与推广

以下文件均在工程根目录。页码与正文一致。

| 页码 | 对应题目 | 文件 | Lean 声明 |
| --- | --- | --- | --- |
| 168 | 76 奇数个正数的循环平均乘积推广 | Extra76.lean | Extra76.general |
| 171 | 77 备注（1）n=0 至 6、（2） | Extra77.lean | Extra77.q77all、Extra77.q771 |
| 174 | 80 非负数平方和加任意实数 k 倍乘积 | Extra80.lean | Extra80.note80 |
| 175–176 | 81 另一形式（1）参数存在、（2）任一符合条件的正参数给出的下界 | Extra81.lean | Extra81.param、Extra81.bound |
| 178 | 83 非负实数 n≥4、实数 k≥n+1 的一般式 | ExtraA83.lean | VolOneA.Note83.general |
| 178 | 83 若错误放宽到 n=3 的反例 | ExtraA83.lean | VolOneA.Note83.false_three |
| 179 | 84 最大常数等于 g 在 [1/2,∞) 上的最小值，由指定四次方程的根取得 | ExtraPower.lean | ExtraPower.optimal84 |
| 179–180 | 85（3）实指数的充要条件，包括负指数和零指数约定 | Power85.lean | Power85.q85_3 |
| 186–187 | 90 实数 k≥1 平方情形的分段下界，及三个特例 6480、10000/729、2401 | Extra90.lean | Extra90.general、Extra90.special |
| 187 | 91 备注中的循环分式和下界 3/2 | Extra9.lean | Extra9.note91 |
| 191–192 | 94 非负数且分母正的附加分式不等式 | Extra9.lean | Extra9.note94 |
| 195 | 95 匿名附题 abc=1 的循环分式和下界 1 | Extra9.lean | Extra9.note95 |
| 199–201 | 99 任意正总和 k 下的上界及取等充要条件 | PartA99.lean | VolOneA.general99 |
| 179 | 84 指定四次方程在 [1/2,∞) 上根的唯一性 | ExtraPower.lean | ExtraPower.root_unique |

