# 第一卷逐题核验索引

原书页码对应书页底部的数字。每题列出主命题的 Lean 声明。点开行号可定位源码。更完整的公理检查见 theorems.csv。

## 第 1 章

| 题号 | 原书页 | 核验范围 | Lean 证明 |
|---|---|---|---|
| 例 1.1.1 | 5 | 校订本主命题 | [BookA.ex01](BookA.lean#L124) |
| 例 1.1.2 | 5 | 校订本主命题 | [BookA.ex02_unscaled](BookA.lean#L495)、[BookA.ex02](BookA.lean#L135) |
| 例 1.1.3 | 6 | 校订本主命题 | [BookA.ex03](BookA.lean#L161)、[BookA.ex03_rpow](BookA.lean#L460) |
| 例 1.1.4 | 6 | 校订本主命题 | [BookA.ex04](BookA.lean#L173) |
| 例 1.1.5 | 6 | 校订本主命题 | [BookA.ex05](BookA.lean#L210) |
| 例 1.1.6 | 7 | 校订本主命题 | [BookF.ex06](BookF.lean#L130) |
| 例 1.1.7 | 8 | 校订本主命题 | [BookA.ex07](BookA.lean#L239) |
| 例 1.1.8 | 8 | 校订本主命题 | [BookF.ex08](BookF.lean#L17) |
| 例 1.1.9 | 8 | 校订本主命题 | [BookA.ex09](BookA.lean#L272) |
| 例 1.1.10 | 9 | 校订本主命题 | [BookA.ex10](BookA.lean#L283) |
| 例 1.1.11 | 9 | 校订本主命题 | [BookA.ex11](BookA.lean#L301) |
| 例 1.1.12 | 10 | 校订本主命题 | [BookA.ex12](BookA.lean#L321) |
| 例 1.1.13 | 10 | 校订本主命题 | [BookA.ex13](BookA.lean#L346) |
| 例 1.1.14 | 11 | 校订本主命题 | [BookA.ex14](BookA.lean#L374) |
| 例 1.1.15 | 11 | 校订本主命题 | [BookA.ex15](BookA.lean#L413) |
| 例 1.1.16 | 12 | 上界与最优性 | [BookA.ex16](BookA.lean#L489)、[BookA.ex16_sharp](BookA.lean#L445) |
| 例 1.2.1 | 13 | 校订本主命题 | [BookB.ex121](BookB.lean#L27) |
| 例 1.2.2 | 14 | 校订本主命题 | [BookB.ex122](BookB.lean#L47) |
| 例 1.2.3 | 14 | 校订本主命题 | [BookB.ex123](BookB.lean#L71) |
| 例 1.2.4 | 14 | 校订本主命题 | [BookB.ex124](BookB.lean#L115) |
| 例 1.2.5 | 15 | 校订本主命题 | [BookB.ex125](BookB.lean#L129) |
| 例 1.2.6 | 15 | 校订本主命题 | [BookB.ex126](BookB.lean#L135) |
| 例 1.2.7 | 16 | 校订本主命题 | [BookB.ex127](BookB.lean#L166) |
| 例 1.2.8 | 16 | 校订本主命题 | [BookB.ex128](BookB.lean#L193) |
| 例 1.2.9 | 16 | 校订本主命题 | [BookB.ex129](BookB.lean#L211) |

## 第 2 章

| 题号 | 原书页 | 核验范围 | Lean 证明 |
|---|---|---|---|
| 例 2.1.1 | 19 | 校订本主命题 | [BookB.ex211](BookB.lean#L247) |
| 例 2.1.2 | 19 | 校订本主命题 | [BookB.ex212](BookB.lean#L279) |
| 例 2.1.3 | 19 | 校订本主命题 | [BookB.ex213](BookB.lean#L324) |
| 例 2.1.4 | 20 | 校订本主命题 | [BookB.ex214](BookB.lean#L354) |
| 例 2.1.5 | 20 | 校订本主命题 | [BookB.ex215](BookB.lean#L386) |
| 例 2.1.6 | 21 | 校订本主命题 | [BookB.ex216](BookB.lean#L419) |
| 例 2.1.7 | 21 | 校订本主命题 | [BookB.ex217](BookB.lean#L441) |
| 例 2.1.8 | 22 | 校订本主命题 | [BookB.ex218](BookB.lean#L515) |
| 例 2.1.9 | 22 | 校订本主命题 | [BookB.ex219](BookB.lean#L528)、[BookC.ex219](BookC.lean#L339) |
| 例 2.1.10 | 23 | 校订本主命题 | [BookC.ex2110](BookC.lean#L18) |
| 例 2.1.11 | 23 | 校订本主命题 | [BookC.ex2111](BookC.lean#L48) |
| 例 2.1.12 | 24 | 校订本主命题 | [BookC.ex2112](BookC.lean#L68) |
| 例 2.1.13 | 24 | 校订本主命题 | [BookC.ex2113_first](BookC.lean#L132)、[BookC.ex2113_real](BookC.lean#L111) |
| 例 2.1.14 | 25 | 分母和 r 范围一并修订。另核对两组反例 | [BookD.corrected](BookD.lean#L96)、[BookD.original_false](BookD.lean#L16)、[BookD.denominator_only_false](BookD.lean#L23) |
| 例 2.1.15 | 26 | 校订本主命题 | [BookC.ex2115](BookC.lean#L384) |
| 例 2.1.16 | 26 | 校订本主命题 | [BookG.ex16](BookG.lean#L97) |
| 例 2.2.1 | 28 | 校订本主命题 | [BookC.ex221](BookC.lean#L174) |
| 例 2.2.2 | 28 | 含第三问反例 | [BookC.ex222_first](BookC.lean#L198)、[BookC.ex222_second](BookC.lean#L213)、[BookC.ex222_counter](BookC.lean#L405) |
| 例 2.2.3 | 29 | 校订本主命题 | [BookC.ex223](BookC.lean#L243) |
| 例 2.2.4 | 30 | 校订本主命题 | [BookC.ex224](BookC.lean#L583) |
| 例 2.2.5 | 30 | 校订本主命题 | [BookC.ex225](BookC.lean#L607) |
| 例 2.2.6 | 30 | 校订本主命题 | [BookC.ex226](BookC.lean#L635) |
| 例 2.2.7 | 30 | 校订本主命题 | [BookC.ex227](BookC.lean#L666) |
| 例 2.2.8 | 31 | 校订本主命题 | [BookC.ex228](BookC.lean#L706) |
| 例 2.2.9 | 31 | 校订本主命题 | [BookC.ex229](BookC.lean#L730) |
| 例 2.2.10 | 31 | 校订本主命题 | [BookC.ex2210](BookC.lean#L274) |

## 第 3 章

| 题号 | 原书页 | 核验范围 | Lean 证明 |
|---|---|---|---|
| 例 3.1.1 | 34 | 校订本主命题 | [VolOneA.ex311](PartA.lean#L13) |
| 例 3.1.2 | 34 | 校订本主命题 | [VolOneA.ex312](PartA.lean#L26) |
| 例 3.1.3 | 34 | 校订本主命题 | [VolOneA.ex313](PartA.lean#L40) |
| 例 3.1.4 | 35 | 校订本主命题 | [VolOneA.ex314](PartA.lean#L51) |
| 例 3.1.5 | 35 | 校订本主命题 | [VolOneA.ex315](PartA.lean#L60) |
| 例 3.1.6 | 35 | 校订本主命题 | [VolOneA.ex316](PartA.lean#L68) |
| 例 3.2.1 | 36 | 校订本主命题 | [VolOneA.ex321](PartA.lean#L91) |
| 例 3.2.2 | 38 | 校订本主命题 | [VolOneA.ex322](PartA.lean#L104) |
| 例 3.2.3 | 38 | 校订本主命题 | [VolOneA.ex323](PartA.lean#L152) |
| 例 3.2.4 | 39 | 校订本主命题 | [VolOneA.ex324](PartA.lean#L170) |
| 例 3.2.5 | 39 | 校订本主命题 | [VolOneA.ex325](PartA.lean#L112) |
| 例 3.2.6 | 40 | 校订本主命题 | [VolOneA.ex326](PartA2.lean#L118) |
| 例 3.2.7 | 41 | 校订本主命题 | [VolOneA.ex327](PartA.lean#L223) |
| 例 3.2.8 | 42 | 校订本主命题 | [VolOneA.ex328](PartA.lean#L198) |
| 例 3.2.9 | 42 | 校订本主命题 | [VolOneA.ex329](PartA2.lean#L22) |

## 第 4 章

| 题号 | 原书页 | 核验范围 | Lean 证明 |
|---|---|---|---|
| 例 4.1.1 | 46 | 按修订条件 0 < xᵢ ≤ 1 证明。原命题反例见 BookE.jensen_example_false | [VolOneA.ex411](PartA4.lean#L57) |
| 例 4.1.2 | 47 | 校订本主命题 | [VolOneA.ex412](PartA4.lean#L100) |
| 例 4.1.3 | 47 | 校订本主命题 | [VolOneA.ex413](PartA4.lean#L177) |
| 例 4.1.4 | 47 | 校订本主命题 | [VolOneA.ex414](PartA4.lean#L215) |
| 例 4.1.5 | 48 | 校订本主命题 | [VolOneA.ex415](PartA4.lean#L248) |
| 例 4.1.6 | 48 | 校订本主命题 | [VolOneA.ex416](PartA4.lean#L190) |
| 例 4.1.7 | 49 | 校订本主命题 | [VolOneA.ex417](PartA4.lean#L275) |
| 例 4.1.8 | 49 | 校订本主命题 | [VolOneA.ex418](PartA4.lean#L343) |
| 例 4.2.1 | 50 | 校订本主命题 | [VolOneA.ex421](PartA42.lean#L13) |
| 例 4.2.2 | 51 | 校订本主命题 | [VolOneA.ex422](PartA42.lean#L28) |
| 例 4.2.3 | 52 | 校订本主命题 | [VolOneA.ex423](PartA42.lean#L68) |
| 例 4.2.4 | 53 | 校订本主命题 | [VolOneA.ex424](PartA42.lean#L133) |
| 例 4.2.5 | 53 | 校订本主命题 | [VolOneA.ex425](PartA42.lean#L220) |
| 例 4.2.6 | 54 | 校订本主命题 | [VolOneA.ex426](PartA42.lean#L255) |
| 例 4.2.7 | 55 | 校订本主命题 | [VolOneA.ex427](PartA42.lean#L305) |
| 例 4.2.8 | 55 | 校订本主命题 | [VolOneA.ex428](PartA42.lean#L314) |
| 例 4.2.9 | 55 | 校订本主命题 | [VolOneA.ex429](PartA42.lean#L494) |

## 第 5 章

| 题号 | 原书页 | 核验范围 | Lean 证明 |
|---|---|---|---|
| 例 5.1.1 | 58 | 校订本主命题 | [VolOneA.ex511](PartA5.lean#L41) |
| 例 5.1.2 | 58 | 校订本主命题 | [VolOneA.ex512](PartA5.lean#L62) |
| 例 5.1.3 | 58 | 校订本主命题 | [VolOneA.ex513](PartA5.lean#L93) |
| 例 5.1.4 | 59 | 校订本主命题 | [VolOneA.ex514](PartA5.lean#L121) |
| 例 5.1.5 | 60 | 校订本主命题 | [VolOneA.ex515](PartA5.lean#L137) |
| 例 5.1.6 | 60 | 校订本主命题 | [VolOneA.ex516](PartA5.lean#L180) |
| 例 5.1.7 | 61 | 校订本主命题 | [VolOneA.ex517](PartA5.lean#L225) |
| 例 5.2.1 | 62 | 校订本主命题 | [VolOneA.ex521](PartA5.lean#L271) |
| 例 5.2.2 | 63 | 校订本主命题 | [VolOneA.ex522](PartA5.lean#L366) |
| 例 5.2.3 | 63 | 校订本主命题 | [VolOneA.ex523](PartA5.lean#L377) |
| 例 5.2.4 | 64 | 校订本主命题 | [VolOneA.ex524](PartA5.lean#L395) |
| 例 5.2.5 | 64 | 校订本主命题 | [VolOneA.ex525](PartA5.lean#L424) |
| 例 5.2.6 | 65 | 校订本主命题 | [VolOneA.ex526](PartA5.lean#L298) |
| 例 5.2.7 | 65 | 校订本主命题 | [VolOneA.ex527](PartA5.lean#L342) |

## 第 6 章

| 题号 | 原书页 | 核验范围 | Lean 证明 |
|---|---|---|---|
| 例 6.0.1 | 67 | 校订本主命题 | [PartB.ex601](PartB.lean#L12) |
| 例 6.1.1 | 68 | 校订本主命题 | [PartB.ex611](PartB.lean#L15) |
| 例 6.1.2 | 69 | 校订本主命题 | [PartB.ex612](PartB.lean#L35) |
| 例 6.1.3 | 69 | 校订本主命题 | [PartB.ex613](PartB.lean#L50) |
| 例 6.1.4 | 70 | 沿用题中关于正根 d 的假设 | [PartB.ex614](PartB.lean#L104) |
| 例 6.1.5 | 71 | 校订本主命题 | [PartB.ex615](PartB.lean#L153) |
| 例 6.2.1 | 72 | 校订本主命题 | [PartB.ex621](PartB.lean#L291) |
| 例 6.2.2 | 72 | 校订本主命题 | [PartB.ex622](PartB.lean#L196) |
| 例 6.2.3 | 73 | 校订本主命题 | [PartB.ex623](PartB.lean#L216)、[PartB.ex623_cube](PartB.lean#L227) |
| 例 6.2.4 | 74 | 校订本主命题 | [PartB.ex624](PartB.lean#L319) |

## 第 7 章

| 题号 | 原书页 | 核验范围 | Lean 证明 |
|---|---|---|---|
| 例 7.1.1 | 76 | 校订本主命题 | [PartB.ex711](PartB.lean#L400) |
| 例 7.1.2 | 77 | 取一般命题 n=3，指数为 3 和 2 | [PartB.ex712_general](PartB.lean#L479) |
| 例 7.1.3 | 77 | 等价的六次幂形式 | [PartB.ex713](PartB.lean#L568) |
| 例 7.1.4 | 78 | 校订本主命题 | [PartB.ex714](PartB.lean#L406) |
| 例 7.2.1 | 79 | 校订本主命题 | [PartB.ex721](PartB.lean#L611) |
| 例 7.2.2 | 79 | 校订本主命题 | [PartB.ex722](PartB.lean#L576) |
| 例 7.2.3 | 80 | 修正方向 | [PartB.ex723](PartB.lean#L617) |
| 例 7.2.4 | 80 | 使用严格条件 | [PartB.ex724](PartB.lean#L654) |
| 例 7.2.5 | 81 | 修正方向 | [PartB.ex725](PartB.lean#L138) |
| 例 7.2.6 | 82 | 校订本主命题 | [PartB.ex726](PartB.lean#L430) |

## 第 8 章

| 题号 | 原书页 | 核验范围 | Lean 证明 |
|---|---|---|---|
| 例 8.1.1 | 87 | 校订本主命题 | [PartB8.ex811](PartB8.lean#L94) |
| 例 8.1.2 | 87 | 校订本主命题 | [PartB8.ex812](PartB8.lean#L397) |
| 例 8.1.3 | 87 | 校订本主命题 | [PartB8.ex813](PartB8.lean#L130) |
| 例 8.1.4 | 88 | 校订本主命题 | [PartB8.ex814](PartB8.lean#L142) |
| 例 8.1.5 | 88 | 校订本主命题 | [PartB8.ex815](PartB8.lean#L412) |
| 例 8.1.6 | 88 | 校订本主命题 | [PartB8.ex816](PartB8.lean#L420) |
| 例 8.2.1 | 89 | 校订本主命题 | [PartB8.ex821](PartB8.lean#L99) |
| 例 8.2.2 | 90 | 校订本主命题 | [PartB8.ex822](PartB8.lean#L437) |
| 例 8.2.3 | 90 | 校订本主命题 | [PartB8.ex823](PartB8.lean#L264) |
| 例 8.2.4 | 91 | 校订本主命题 | [PartB8.ex824](PartB8.lean#L154) |
| 例 8.2.5 | 91 | 校订本主命题 | [PartB8.ex825](PartB8.lean#L461) |
| 例 8.2.6 | 91 | 校订本主命题 | [PartB8.ex826](PartB8.lean#L305) |
| 例 8.2.7 | 92 | 校订本主命题 | [PartB8.ex827](PartB8.lean#L104) |
| 例 8.2.8 | 93 | 校订本主命题 | [PartB8.ex828](PartB8.lean#L113) |
| 例 8.3.1 | 94 | 三元和四元结论及推广范围 | [PartB8.ex831](PartB8.lean#L741)、[PartB8.ex831_four](PartB8.lean#L747)、[PartB8.ex831_large](PartB8.lean#L752) |
| 例 8.3.2 | 94 | 等价的六次幂形式 | [PartB8.ex832](PartB8.lean#L119) |
| 例 8.3.3 | 95 | 校订本主命题 | [PartB8.ex833](PartB8.lean#L163) |
| 例 8.3.4 | 95 | 校订本主命题 | [PartB8.ex834](PartB8.lean#L175) |
| 例 8.3.5 | 96 | 校订本主命题 | [PartB8.ex835](PartB8.lean#L187) |
| 例 8.3.6 | 96 | 校订本主命题 | [PartB8.ex836](PartB8.lean#L777) |
| 例 8.3.7 | 97 | 校订本主命题 | [PartB8.ex837](PartB8.lean#L795) |
| 例 8.3.8 | 97 | 校订本主命题 | [PartB8.ex838](PartB8.lean#L196) |
| 例 8.3.9 | 98 | 校订本主命题 | [PartB8.ex839](PartB8.lean#L812) |
| 例 8.4.1 | 99 | 校订本主命题 | [PartB8.ex841](PartB8.lean#L345) |
| 例 8.4.2 | 100 | 校订本主命题 | [PartB8.ex842](PartB8.lean#L388) |
| 例 8.4.3 | 101 | 校订本主命题 | [PartB8.ex843](PartB8.lean#L569) |
| 例 8.4.4 | 102 | 校订本主命题 | [PartB8.ex844](PartB8.lean#L592) |
| 例 8.4.5 | 102 | 校订本主命题 | [PartB8.ex845](PartB8.lean#L646) |
| 例 8.4.6 | 103 | 校订本主命题 | [PartB8.ex846](PartB8.lean#L611) |
| 例 8.4.7 | 104 | 校订本主命题 | [PartB8.ex847](PartB8.lean#L733) |

## 第 9 章

| 题号 | 原书页 | 核验范围 | Lean 证明 |
|---|---|---|---|
| 第 1 题 | 109 | 校订本主命题 | [PartC2.q1](PartC2.lean#L54) |
| 第 2 题 | 110 | 校订本主命题 | [PartC2.q2](PartC2.lean#L331) |
| 第 3 题 | 111 | 原题及循环变式各有证明 | [PartC.q3print](PartC.lean#L35)、[PartC.q3](PartC.lean#L14) |
| 第 4 题 | 111 | 校订本主命题 | [PartC.q4](PartC.lean#L385) |
| 第 5 题 | 112 | 校订本主命题 | [PartC.q5](PartC.lean#L836) |
| 第 6 题 | 112 | 校订本主命题 | [PartC.q6](PartC.lean#L132) |
| 第 7 题 | 113 | 校订本主命题 | [PartC.q7](PartC.lean#L449) |
| 第 8 题 | 113 | 校订本主命题 | [PartC.q8](PartC.lean#L402) |
| 第 9 题 | 114 | 校订本主命题 | [PartC.q9](PartC.lean#L800) |
| 第 10 题 | 115 | 校订本主命题 | [PartC.q10](PartC.lean#L759) |
| 第 11 题 | 115 | 校订本主命题 | [PartC.q11](PartC.lean#L587) |
| 第 12 题 | 115 | 校订本主命题 | [PartC.q12](PartC.lean#L43) |
| 第 13 题 | 116 | 校订本主命题 | [PartC.q13](PartC.lean#L53) |
| 第 14 题 | 116 | 校订本主命题 | [PartC.q14](PartC.lean#L617) |
| 第 15 题 | 117 | 校订本主命题 | [PartC.q15](PartC.lean#L658) |
| 第 16 题 | 118 | 校订本主命题 | [PartC.q16](PartC.lean#L168) |
| 第 17 题 | 119 | 校订本主命题 | [PartC.q17](PartC.lean#L602) |
| 第 18 题 | 120 | 校订本主命题 | [PartC.q18](PartC.lean#L707) |
| 第 19 题 | 120 | 上界与可达性 | [PartC.q19](PartC.lean#L1315)、[PartC.q19attained](PartC.lean#L1248) |
| 第 20 题 | 121 | 校订本主命题 | [PartC.q20](PartC.lean#L849) |
| 第 21 题 | 122 | 校订本主命题 | [PartC.q21](PartC.lean#L514) |
| 第 22 题 | 123 | 校订本主命题 | [PartC.q22](PartC.lean#L422) |
| 第 23 题 | 123 | 校订本主命题 | [PartC.q23](PartC.lean#L682) |
| 第 24 题 | 123 | 校订本主命题 | [PartC.q24](PartC.lean#L64) |
| 第 25 题 | 124 | 校订本主命题 | [PartC.q25](PartC.lean#L71) |
| 第 26 题 | 125 | 校订本主命题 | [PartC.q26](PartC.lean#L231) |
| 第 27 题 | 125 | 校订本主命题 | [PartC.q27](PartC.lean#L266) |
| 第 28 题 | 126 | 校订本主命题 | [PartC.q28](PartC.lean#L81) |
| 第 29 题 | 127 | 校订本主命题 | [PartC.q29](PartC.lean#L97) |
| 第 30 题 | 127 | 校订本主命题 | [PartC.q30](PartC.lean#L468) |
| 第 31 题 | 128 | 校订本主命题 | [PartC.q31](PartC.lean#L307) |
| 第 32 题 | 129 | 校订本主命题 | [PartC.q32](PartC.lean#L1045) |
| 第 33 题 | 130 | 校订本主命题 | [PartC.q33](PartC.lean#L530) |
| 第 34 题 | 130 | 校订本主命题 | [PartC.q34](PartC.lean#L1143) |
| 第 35 题 | 131 | 校订本主命题 | [PartC.q35](PartC.lean#L888) |
| 第 36 题 | 132 | 校订本主命题 | [PartC.q36](PartC.lean#L543) |
| 第 37 题 | 133 | 校订本主命题 | [PartC.q37](PartC.lean#L495) |
| 第 38 题 | 133 | 校订本主命题 | [PartC.q38](PartC.lean#L1086) |
| 第 39 题 | 134 | 校订本主命题 | [PartC.q39](PartC.lean#L924) |
| 第 40 题 | 134 | 校订本主命题 | [PartC.q40](PartC.lean#L991) |
| 第 41 题 | 135 | 校订本主命题 | [PartC.q41](PartC.lean#L558) |
| 第 42 题 | 136 | 两式分别证明 | [PartC2.q42a](PartC2.lean#L422)、[PartC2.q42b](PartC2.lean#L434) |
| 第 43 题 | 137 | 校订本主命题 | [PartC2.q43](PartC2.lean#L490) |
| 第 44 题 | 137 | 校订本主命题 | [PartC2.q44](PartC2.lean#L713) |
| 第 45 题 | 138 | 校订本主命题 | [PartC2.q45](PartC2.lean#L87) |
| 第 46 题 | 139 | 校订本主命题 | [PartC2.q46](PartC2.lean#L446) |
| 第 47 题 | 140 | 校订本主命题 | [PartC2.q47](PartC2.lean#L468) |
| 第 48 题 | 141 | 校订本主命题 | [PartC2.q48](PartC2.lean#L231) |
| 第 49 题 | 141 | 校订本主命题 | [PartC2.q49](PartC2.lean#L551) |
| 第 50 题 | 142 | 校订本主命题 | [PartC2.q50](PartC2.lean#L778) |
| 第 51 题 | 143 | 校订本主命题 | [PartC2.q51](PartC2.lean#L377) |
| 第 52 题 | 144 | 校订本主命题 | [PartC2.q52](PartC2.lean#L226) |
| 第 53 题 | 145 | 校订本主命题 | [PartC2.q53](PartC2.lean#L251) |
| 第 54 题 | 146 | 校订本主命题 | [PartC2.q54](PartC2.lean#L590) |
| 第 55 题 | 147 | 最小正指数及其最优性 | [PartC2.q55](PartC2.lean#L973) |
| 第 56 题 | 148 | 校订本主命题 | [PartC2.q56](PartC2.lean#L121) |
| 第 57 题 | 150 | 校订本主命题 | [PartC2.q57](PartC2.lean#L1075) |
| 第 58 题 | 151 | 校订本主命题 | [PartC2.q58](PartC2.lean#L286) |
| 第 59 题 | 152 | 校订本主命题 | [PartC2.q59](PartC2.lean#L164) |
| 第 60 题 | 153 | 校订本主命题 | [PartC2.q60](PartC2.lean#L650) |
| 第 61 题 | 154 | 校订本主命题 | [PartC2.q61](PartC2.lean#L864) |
| 第 62 题 | 154 | 校订本主命题 | [PartC2.q62](PartC2.lean#L526) |
| 第 63 题 | 155 | 校订本主命题 | [PartC2.q63](PartC2.lean#L310) |
| 第 64 题 | 155 | 校订本主命题 | [VolOneA.q64](PartA64.lean#L41) |
| 第 65 题 | 156 | 校订本主命题 | [VolOneA.q65](PartA65.lean#L41) |
| 第 66 题 | 157 | 校订本主命题 | [VolOneA.q66](PartA64.lean#L80) |
| 第 67 题 | 158 | 校订本主命题 | [VolOneA.q67](PartA65.lean#L102) |
| 第 68 题 | 159 | 校订本主命题 | [VolOneA.q68](PartA64.lean#L126) |
| 第 69 题 | 160 | 校订本主命题 | [VolOneA.q69](PartA64.lean#L161) |
| 第 70 题 | 161 | 校订本主命题 | [VolOneA.q70](PartA70.lean#L30) |
| 第 71 题 | 162 | 校订本主命题 | [VolOneA.q71](PartA71.lean#L108) |
| 第 72 题 | 163 | 校订本主命题 | [VolOneA.q72](PartA72.lean#L37) |
| 第 73 题 | 163 | 校订本主命题 | [VolOneA.q73](PartA73.lean#L41) |
| 第 74 题 | 165 | 校订本主命题 | [VolOneA.q74](PartA74.lean#L16)、[VolOneA.q74_eq](PartA74.lean#L34) |
| 第 75 题 | 166 | 校订本主命题 | [VolOneA.q75](PartA75.lean#L13)、[VolOneA.q75_eq](PartA75.lean#L39) |
| 第 76 题 | 167 | 校订本主命题 | [VolOneA.q76](PartA76.lean#L144) |
| 第 77 题 | 168 | 校订本主命题 | [PartD.q77](PartD.lean#L40) |
| 第 78 题 | 171 | 校订本主命题 | [PartD.q78](PartD.lean#L745) |
| 第 79 题 | 172 | 校订本主命题 | [PartD.q79](PartD.lean#L293) |
| 第 80 题 | 172 | 一般项数的下界与可达性 | [PartD80.q80_lower](PartD80.lean#L205)、[PartD80.q80_attained](PartD80.lean#L209) |
| 第 81 题 | 174 | 校订本主命题 | [PartD.q81](PartD.lean#L302)、[PartD.q81_sharp](PartD.lean#L333) |
| 第 82 题 | 176 | 校订本主命题 | [PartD.q82](PartD.lean#L822) |
| 第 83 题 | 176 | 校订本主命题 | [PartD83.q83](PartD83.lean#L111) |
| 第 84 题 | 178 | 原下界及最佳常数的刻画 | [ExtraPower.q84](ExtraPower.lean#L47)、[PartD.q84](PartD.lean#L351)、[ExtraPower.optimal84](ExtraPower.lean#L63) |
| 第 85 题 | 179 | 三问，含反例、实指数范围和零指数约定 | [PartD.q85_two](PartD.lean#L615)、[PartD.q85_counterexample](PartD.lean#L624)、[PartD.q85_three](PartD.lean#L626)、[Power85.q85_3](Power85.lean#L210) |
| 第 86 题 | 180 | 校订本主命题 | [PartD.q86](PartD.lean#L471) |
| 第 87 题 | 182 | 校订本主命题 | [PartD.q87](PartD.lean#L494) |
| 第 88 题 | 183 | 校订本主命题 | [PartD88.q88](PartD88.lean#L128) |
| 第 89 题 | 184 | 三问及常数最优性 | [PartD.q891](PartD.lean#L366)、[PartD.q892](PartD.lean#L370)、[PartD.q893](PartD.lean#L374)、[PartD.q893_sharp](PartD.lean#L379) |
| 第 90 题 | 184 | 校订本主命题 | [PartD90.q90](PartD90.lean#L123) |
| 第 91 题 | 187 | 校订本主命题 | [PartD.q91](PartD.lean#L221) |
| 第 92 题 | 188 | 校订本主命题 | [PartD.q92](PartD.lean#L260) |
| 第 93 题 | 189 | 校订本主命题 | [PartD.q93](PartD.lean#L551) |
| 第 94 题 | 190 | 校订本主命题 | [Last.q94](Last94.lean#L38) |
| 第 95 题 | 193 | 校订本主命题 | [Last.q95](Last95.lean#L94) |
| 第 96 题 | 195 | 校订本主命题 | [Last.q96](Last96.lean#L27) |
| 第 97 题 | 197 | 校订本主命题 | [Last.q97](Last97.lean#L38) |
| 第 98 题 | 198 | 校订本主命题 | [Last.q98](Last98.lean#L45) |
| 第 99 题 | 199 | 一般 n，含取等充要条件及任意正总和推广 | [VolOneA.q99](PartA99.lean#L367)、[VolOneA.P99.witness](PartA99.lean#L332)、[VolOneA.general99](PartA99.lean#L416) |
