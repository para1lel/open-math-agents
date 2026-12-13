import OMAReductions.R_oeis_a280455_R1

-- Step oeis-a280455.R1.H1: hypothesis H1 of reduction oeis-a280455.R1
-- Credit: @para1lel
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 1000000000 →     ∃ x y z : ℕ, 0 < z ∧       n = x * (3 * x - 1) / 2 + y * (3 * y + 1) / 2 + Fintype.card (Nat.Partition z)

/-!
# Two pentagonal numbers and a partition number

We give a kernel verification of Qing-Hu Hou's range 1 to 10^9 recorded in
https://oeis.org/A280455. Euler's pentagonal series certifies a small table of
partition numbers. For the other two summands we construct polynomials whose
supports are the quotients of pentagonal numbers in each residue modulo 35.
Only twelve residues occur for each summand. Products are computed in base
4096, which is larger than the number of indices contributing from one row.
We project their digit supports onto bit positions 12q modulo 58000001.
The largest quotient considered after translation by a partition number is
smaller than this modulus, and the multiplier 12 is invertible modulo it.
The intermediate integers are stored with proofs of their defining equations.

The partition table proof adapts @Cameron-Lyons' A236107 reduction (#187502)
via the LTS Wiki and the original argument of @prathameshnium (#86959).
https://github.com/lefttosolve2/open-math-agents/blob/7ce02fab9068995bcb2394ac759cba005bbc5174/reductions/oeis-a236107.R1.H1.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/fb32c54748f6c54cf92e90d8cfc997280a658c40/proofs/OeisA41.noPowerPartitionNumber.R1.H1.R1.H1.lean
The product-digit proof adapts @QYshen-0521 (#203873, inspired by #183715)
via the LTS Wiki and our cyclic compression from A349661.
https://github.com/lefttosolve2/open-math-agents/blob/c7d0d489bcd3585db84b149209bfa5715a814559/proofs/oeis-a303389.R1.H2.R1.H1.lean
-/

namespace Pentagonal35

private def partitionVal (i : ℕ) : ℕ := Fintype.card (Nat.Partition i)
open PowerSeries PowerSeries.WithPiTopology

/-- `(-1)^j`. -/
private def sgn (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

/-- The pentagonal number of `j`. -/
private def pP (j : ℕ) : ℕ := pentagonal (j : ℤ)

/-- The pentagonal number of `-j`. -/
private def pN (j : ℕ) : ℕ := pentagonal (-(j : ℤ))

/-- The terms of index `j` and `-j` of the pentagonal series truncated at degree `N`, at `b`. -/
private def term (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then ((b ^ pP j : ℕ) : ℤ) else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ pN j : ℕ) : ℤ) else 0))

/-- `term N b j`, divided by `b ^ pP j`. -/
private def leaf (N b j : ℕ) : ℤ :=
  sgn j * ((if pP j ≤ N then 1 else 0) +
    (if 0 < j ∧ pN j ≤ N then ((b ^ (pN j - pP j) : ℕ) : ℤ) else 0))

/-- A pair `(v, o)` with `v * b ^ o` the sum of `term N b j` for `lo ≤ j < lo + len`.
The balanced split keeps every intermediate number small. -/
private def node (N b : ℕ) : ℕ → ℕ → ℕ → ℤ × ℕ
  | 0, lo, len => (∑ i ∈ Finset.range len, term N b (lo + i), 0)
  | d + 1, lo, len =>
    if len = 0 then (0, 0) else
    if len = 1 then (leaf N b lo, pP lo) else
    let l := node N b d lo (len / 2)
    let r := node N b d (lo + len / 2) (len - len / 2)
    let o := min l.2 r.2
    (l.1 * ((b ^ (l.2 - o) : ℕ) : ℤ) + r.1 * ((b ^ (r.2 - o) : ℕ) : ℤ), o)

/-! ## Correctness of the tree -/

lemma pP_le_pN (j : ℕ) : pP j ≤ pN j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [pP, pN]
  · exact (pentagonal_lt_pentagonal_neg (by exact_mod_cast hj)).le

lemma leaf_spec (N b j : ℕ) : leaf N b j * ((b ^ pP j : ℕ) : ℤ) = term N b j := by
  have h := pP_le_pN j
  have hp : (b ^ pN j : ℕ) = b ^ (pN j - pP j) * b ^ pP j := by
    rw [← pow_add, Nat.sub_add_cancel h]
  unfold leaf term
  rw [hp]
  push_cast
  split_ifs <;> ring

lemma node_spec (N b : ℕ) (d : ℕ) : ∀ lo len : ℕ,
    (node N b d lo len).1 * ((b ^ (node N b d lo len).2 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range len, term N b (lo + i) := by
  induction d with
  | zero => intro lo len; simp [node]
  | succ d ih =>
    intro lo len
    rw [node]
    split_ifs with h0 h1
    · simp [h0]
    · subst h1
      simpa using leaf_spec N b lo
    · dsimp only
      have hl := ih lo (len / 2)
      have hr := ih (lo + len / 2) (len - len / 2)
      set l := node N b d lo (len / 2)
      set r := node N b d (lo + len / 2) (len - len / 2)
      have hsplit : len = len / 2 + (len - len / 2) := by omega
      have hsum : ∑ i ∈ Finset.range len, term N b (lo + i) =
          ∑ i ∈ Finset.range (len / 2), term N b (lo + i) +
            ∑ i ∈ Finset.range (len - len / 2), term N b (lo + len / 2 + i) := by
        conv_lhs => rw [hsplit]
        rw [Finset.sum_range_add]
        simp only [add_assoc]
      rw [hsum]
      have e1 : ((b ^ (l.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ l.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_left _ _)]
      have e2 : ((b ^ (r.2 - min l.2 r.2) : ℕ) : ℤ) * ((b ^ min l.2 r.2 : ℕ) : ℤ) =
          ((b ^ r.2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (min_le_right _ _)]
      rw [← hl, ← hr]
      linear_combination l.1 * e1 + r.1 * e2

/-! ## The pentagonal series, truncated and evaluated -/

lemma negOnePow_natCast (j : ℕ) : ((Int.negOnePow (j : ℤ) : ℤˣ) : ℤ) = sgn j := by
  unfold sgn
  split_ifs with h
  · rw [Int.negOnePow_even _ ((Int.even_coe_nat j).2 (Nat.even_iff.2 h))]; rfl
  · rw [Int.negOnePow_odd _ ((Int.odd_coe_nat j).2 (Nat.odd_iff.2 (by omega)))]; rfl

lemma coeff_pP (j : ℕ) : coeff (pP j) (pentagonalSeries ℤ) = sgn j := by
  rw [pP, coeff_pentagonalSeries_pentagonal]
  simp [negOnePow_natCast]

lemma coeff_pN (j : ℕ) : coeff (pN j) (pentagonalSeries ℤ) = sgn j := by
  rw [pN, coeff_pentagonalSeries_pentagonal, Int.negOnePow_neg]
  simp [negOnePow_natCast]

lemma abs_coeff_le_one (i : ℕ) : |coeff i (pentagonalSeries ℤ)| ≤ 1 := by
  by_cases hi : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hi
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd k with h | h
    · rw [Int.negOnePow_even _ h]; simp
    · rw [Int.negOnePow_odd _ h]; simp
  · rw [coeff_pentagonalSeries_eq_zero _ hi]; simp

lemma pP_inj : Function.Injective pP := fun a c h => by
  have := pentagonal_injective h
  exact_mod_cast this

lemma pN_inj : Function.Injective pN := fun a c h => by
  have := pentagonal_injective h
  have : (a : ℤ) = c := by linarith
  exact_mod_cast this

/-- The truncated pentagonal series at `b`, as a sparse sum. -/
lemma sum_reindex (N J b : ℕ) (hJ1 : N < pentagonal ((J : ℤ) + 1))
    (hJ2 : N < pentagonal (-((J : ℤ) + 1))) :
    ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * (b : ℤ) ^ i =
      ∑ j ∈ Finset.range (J + 1), term N b j := by
  set P := pentagonalSeries ℤ
  set A := ((Finset.range (J + 1)).filter (fun j => pP j ≤ N)).image pP
  set B := ((Finset.range (J + 1)).filter (fun j => 0 < j ∧ pN j ≤ N)).image pN
  have hA : ∑ j ∈ Finset.range (J + 1), (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) =
      ∑ i ∈ A, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pP_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pP]
  have hB : ∑ j ∈ Finset.range (J + 1),
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) =
      ∑ i ∈ B, coeff i P * (b : ℤ) ^ i := by
    rw [Finset.sum_image (fun x _ y _ h => pN_inj h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [P, coeff_pN]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hiA
    obtain ⟨c, hc, hac⟩ := Finset.mem_image.1 hiB
    have hc0 := (Finset.mem_filter.1 hc).2.1
    have h := pentagonal_injective hac
    omega
  have hterm : ∀ j, term N b j = (if pP j ≤ N then sgn j * ((b ^ pP j : ℕ) : ℤ) else 0) +
      (if 0 < j ∧ pN j ≤ N then sgn j * ((b ^ pN j : ℕ) : ℤ) else 0) := by
    intro j; unfold term; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, hA, hB,
    ← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset
  · intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2; omega)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ha).2.2; omega)
  · intro i hi hni
    have hiN : i ≤ N := by have := Finset.mem_range.1 hi; omega
    by_contra hne
    have hc : coeff i P ≠ 0 := left_ne_zero_of_mul hne
    have hr : i ∈ Set.range pentagonal := by
      by_contra h
      exact hc (coeff_pentagonalSeries_eq_zero _ h)
    obtain ⟨k, rfl⟩ := hr
    rcases le_or_gt 0 k with hk | hk
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by omega⟩
      have hjJ : j ≤ J := by
        by_contra hjJ
        have := pentagonal_strictMonoOn.monotoneOn (a := (J : ℤ) + 1) (b := (j : ℤ))
          (by simp only [Set.mem_Ici]; positivity) (by simp) (by omega)
        omega
      apply hni
      apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hiN⟩, rfl⟩
    · obtain ⟨c, rfl⟩ : ∃ c : ℕ, k = -(c : ℤ) := ⟨(-k).toNat, by omega⟩
      have hc0 : 0 < c := by omega
      have hcJ : c ≤ J := by
        by_contra hcJ
        have := pentagonal_strictAntiOn.antitoneOn (a := -(c : ℤ)) (b := -((J : ℤ) + 1))
          (by simp only [Set.mem_Iic]; omega) (by simp only [Set.mem_Iic]; omega) (by omega)
        omega
      apply hni
      apply Finset.mem_union_right
      exact Finset.mem_image.2
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc0, hiN⟩, rfl⟩

lemma eval_trunc (N : ℕ) (x : ℤ) :
    (trunc (N + 1) (pentagonalSeries ℤ)).eval x =
      ∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/-! ## Reading coefficients off as digits -/

lemma digits_aux (b : ℤ) (hb : 0 < b) : ∀ (L : ℕ) (d : ℕ → ℤ), (∀ i < L, 0 ≤ d i ∧ d i < b) →
    0 ≤ ∑ i ∈ Finset.range L, d i * b ^ i ∧ ∑ i ∈ Finset.range L, d i * b ^ i < b ^ L ∧
      ∀ m < L, (∑ i ∈ Finset.range L, d i * b ^ i) / b ^ m % b = d m := by
  intro L
  induction L with
  | zero => intro d _; simp
  | succ L ih =>
    intro d hd
    obtain ⟨h0, h1, h2⟩ := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))
    set S := ∑ i ∈ Finset.range L, d (i + 1) * b ^ i
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * b ^ i = d 0 + b * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    obtain ⟨hd0, hd1⟩ := hd 0 (by omega)
    rw [hsum]
    refine ⟨by positivity, ?_, ?_⟩
    · have : S ≤ b ^ L - 1 := by omega
      calc d 0 + b * S ≤ (b - 1) + b * (b ^ L - 1) := by nlinarith
        _ = b ^ (L + 1) - 1 := by ring
        _ < b ^ (L + 1) := by omega
    · intro m hm
      rcases m with _ | m
      · rw [pow_zero, Int.ediv_one, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt hd0 hd1
      · have hdiv : (d 0 + b * S) / b = S := by
          rw [Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt hd0 hd1, zero_add]
        rw [pow_succ', ← Int.ediv_ediv_of_nonneg hb.le, hdiv]
        exact h2 m (by omega)

/-! ## The generating function -/

lemma partitionNumber_eq_card (n : ℕ) :
    (partitionVal n : ℤ) = ((Nat.Partition.restricted n (fun _ => True)).card : ℤ) := by
  simp [partitionVal, Nat.Partition.restricted]

lemma gf : PowerSeries.mk (fun n => (partitionVal n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : PowerSeries.mk (fun n => (partitionVal n : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp only [coeff_mk]
    exact partitionNumber_eq_card n
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

/-- A crude bound: a partition is determined by its part counts. -/
lemma pn_le (n : ℕ) : partitionVal n ≤ 2 ^ (n + n - 1) := by
  have h1 : partitionVal n = (Finset.univ : Finset n.Partition).card := by
    simp [partitionVal]
  have h2 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset n.Partition))
    (t := (Finset.Icc 1 n).finsuppAntidiag n) Nat.Partition.toFinsuppAntidiag
    (fun p _ => Nat.Partition.toFinsuppAntidiag_mem_finsuppAntidiag p)
    ((Nat.Partition.toFinsuppAntidiag_injective n).injOn)
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Nat.card_Icc, Nat.add_sub_cancel] at h2
  rw [h1]
  exact h2.trans (Nat.choose_le_two_pow _ _)

lemma eval_trunc_gen (f : PowerSeries ℤ) (N : ℕ) (x : ℤ) :
    (trunc (N + 1) f).eval x = ∑ i ∈ Finset.range (N + 1), coeff i f * x ^ i := by
  rw [Polynomial.eval_eq_sum_range' (natDegree_trunc_lt _ N)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_trunc, if_pos (Finset.mem_range.1 hi)]

/-- The truncated generating function times the truncated pentagonal series is `1` modulo
`b ^ (N + 1)`, after substituting `X = b`. -/
lemma kronecker_inverse (N : ℕ) (b : ℤ) :
    b ^ (N + 1) ∣ (∑ i ∈ Finset.range (N + 1), (partitionVal i : ℤ) * b ^ i) *
      (∑ i ∈ Finset.range (N + 1), coeff i (pentagonalSeries ℤ) * b ^ i) - 1 := by
  set PG := PowerSeries.mk (fun n => (partitionVal n : ℤ)) with hPG
  have hcoef : ∀ d < N + 1,
      (trunc (N + 1) PG * trunc (N + 1) (pentagonalSeries ℤ) - 1).coeff d = 0 := by
    intro d hd
    have h := trunc_trunc_mul_trunc (n := N + 1) PG (pentagonalSeries ℤ)
    rw [gf, trunc_one] at h
    have h' := congrArg (fun q : Polynomial ℤ => q.coeff d) h
    simp only [coeff_trunc, if_pos hd, ← Polynomial.coe_mul, Polynomial.coeff_coe] at h'
    rw [Polynomial.coeff_sub, h', sub_self]
  have hdvd := Polynomial.eval_dvd (x := b) (Polynomial.X_pow_dvd_iff.mpr hcoef)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one, eval_trunc_gen] at hdvd
  simpa [hPG] using hdvd

/-! ## The computation -/

/-- The degree. -/
private def N0 : ℕ := 127

/-- The number of pentagonal index pairs below the degree. -/
private def J0 : ℕ := 9

/-- The base of the substitution. -/
private def bb : ℕ := 2 ^ 256

/-- `E(bb)`, the truncated pentagonal series at `bb`. -/
private def Ev : ℤ := (node N0 bb 20 0 (J0 + 1)).1 * ((bb ^ (node N0 bb 20 0 (J0 + 1)).2 : ℕ) : ℤ)

/-- The modulus `bb ^ (N0 + 1)`. -/
private def BB : ℤ := ((bb ^ (N0 + 1) : ℕ) : ℤ)

lemma bb_pos : 1 < bb := Nat.one_lt_two_pow (by norm_num)

lemma Ev_eq : Ev = ∑ i ∈ Finset.range (N0 + 1), coeff i (pentagonalSeries ℤ) * (bb : ℤ) ^ i := by
  have h := node_spec N0 bb 20 0 (J0 + 1)
  simp only [zero_add] at h
  unfold Ev
  rw [sum_reindex N0 J0 bb (by decide) (by decide)]
  exact h


private def table : ℕ := 0xe948d467d1c313a4bc897e38a9649214982197418892c8507a8e54536dee8a786290fb395856a81f4f233f7c46dd4cd83f6d8e4338bf23e932bef9f42d5bf8ac28867fe324309562204d71801cd1aafc19b2d14d16e79770146779cd122ae655102aee360e616ae30cc8b8e60b5bdb4c0a163e3308f3d77807f0f152070a4800063cda9b0586071804e360410452c72f03d246e703602b3d02fae09502a1094d025160f9020acfb201cc513d0195062c01641de50138e68f0112b96700f108fc00d3504a00b91f4400a20bd7008dbd83007bdff8006c2d5c005e62d90052498f0047ac75003e60a000363c29002f1d770028e38900237440001eb58e001a933e0016f8db0013d6bc00111ce1000ebf43000cb14c000ae9d400095f0a000809e70006e2cc0005e46b000508cb00044bf50003a94700031dc20002a5d500023f490001e75200019c5600015c2e000125a70000f71d0000cfb60000ae27000091da000079d10000659f000054850000463900003a23000030160000279f0000209d00001aba000015e4000011d500000e8600000bc200000984000007a600000627000004e7000003ea0000031800000273000001ea0000018100000129000000e7000000b000000087000000650000004d000000380000002a0000001e000000160000000f0000000b000000070000000500000003000000020000000100000001

def tab (i : ℕ) := (table >>> (32*i)) % 2^32

/-- Place the 2^depth consecutive table entries in nonoverlapping 256-bit blocks.
Splitting into equally sized halves keeps the intermediate integers small. -/
private def packTree (bits : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, start => f start
  | d+1, start =>
    packTree bits f d start + (packTree bits f d (start+2^d) <<< (bits * 2^d))

private theorem packTree_spec (bits : ℕ) (f : ℕ → ℕ) (d start : ℕ) :
    (packTree bits f d start : ℤ) =
      ∑ i ∈ Finset.range (2^d), (f (start+i) : ℤ) * ((2^bits : ℕ) : ℤ)^i := by
  induction d generalizing start with
  | zero =>
    change (f start : ℤ) = ∑ i ∈ Finset.range 1, (f (start+i) : ℤ) * ((2^bits : ℕ) : ℤ)^i
    rw [Finset.sum_range_one, Nat.add_zero, pow_zero, mul_one]
  | succ d ih =>
    have size : (2:ℕ)^(d+1) = 2^d+2^d := by rw [pow_succ, Nat.mul_two]
    rw [size, Finset.sum_range_add]
    change ((packTree bits f d start + (packTree bits f d (start+2^d) <<< (bits * 2^d)) : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq_mul_pow, pow_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [ih, ih, Finset.sum_mul]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_assoc, pow_add]
    ring

private def packed : ℤ := (packTree 256 tab 7 0 : ℕ)

private theorem pack_eq : packed =
    ∑ i ∈ Finset.range (N0+1), (tab i : ℤ) * (bb : ℤ)^i := by
  have h := packTree_spec 256 tab 7 0
  change packed = ∑ i ∈ Finset.range (N0+1), (tab (0+i) : ℤ) * (bb : ℤ)^i at h
  simpa only [Nat.zero_add] using h

private theorem tableBound (i : Fin 128) : tab i.val < bb := by
  unfold tab bb
  exact (Nat.mod_lt _ (by positivity : 0 < 2^32)).trans
    (Nat.pow_lt_pow_right (by decide) (by decide : 32 < 256))

set_option maxRecDepth 16384 in
private theorem inverseCheck : Ev * packed % BB = 1 := by decide +kernel

theorem tab_eq (k : ℕ) (hk : k ≤ 127) :
    partitionVal k = tab k := by
  have tbl : ∀ i < N0 + 1, 0 ≤ (tab i : ℤ) ∧ (tab i : ℤ) < bb := by
    intro i hi
    refine ⟨Int.natCast_nonneg _, ?_⟩
    exact_mod_cast tableBound ⟨i,hi⟩
  obtain ⟨q0,q1,q2⟩ := digits_aux (bb : ℤ) (by exact_mod_cast Nat.zero_lt_of_lt bb_pos) (N0+1) _ tbl
  rw [← pack_eq] at q0 q1 q2
  have h0 : 0 ≤ packed := q0
  have h1 : packed < BB := by
    rw [BB, Nat.cast_pow]
    exact q1
  have h2 := inverseCheck
  have hb : (0 : ℤ) < bb := by exact_mod_cast (show 0 < bb by have := bb_pos; omega)
  have hBB : BB = (bb : ℤ) ^ (N0 + 1) := by rw [BB, Nat.cast_pow]
  have hB1 : (1 : ℤ) < BB := by
    rw [BB]
    exact_mod_cast Nat.one_lt_pow (by norm_num [N0]) bb_pos
  -- the digits of `P(bb)` are the partition numbers
  have hd : ∀ i < N0 + 1,
      0 ≤ (partitionVal i : ℤ) ∧ (partitionVal i : ℤ) < bb := by
    intro i hi
    refine ⟨Int.natCast_nonneg _, ?_⟩
    have hlt : 2 ^ (i + i - 1) < bb := by
      unfold bb
      exact Nat.pow_lt_pow_right (by norm_num) (by simp only [N0] at hi; omega)
    exact_mod_cast (pn_le i).trans_lt hlt
  obtain ⟨g0, g1, g2⟩ :=
    digits_aux (bb : ℤ) hb (N0 + 1) (fun i => (partitionVal i : ℤ)) hd
  set Pb := ∑ i ∈ Finset.range (N0 + 1), (partitionVal i : ℤ) * (bb : ℤ) ^ i with hPb
  -- `P(bb) * E(bb) ≡ 1` and `E(bb) * packed ≡ 1`, so `P(bb) ≡ packed`
  have e1 : Pb * Ev ≡ 1 [ZMOD BB] := by
    rw [hBB, Ev_eq]
    exact (Int.modEq_iff_dvd.mpr (kronecker_inverse N0 bb)).symm
  have e2 : Ev * packed ≡ 1 [ZMOD BB] := by
    unfold Int.ModEq
    rw [h2, Int.emod_eq_of_lt (by norm_num) hB1]
  have e3 : Pb ≡ packed [ZMOD BB] := by
    calc Pb = Pb * 1 := (mul_one _).symm
      _ ≡ Pb * (Ev * packed) [ZMOD BB] := (e2.mul_left Pb).symm
      _ = (Pb * Ev) * packed := by ring
      _ ≡ 1 * packed [ZMOD BB] := e1.mul_right packed
      _ = packed := one_mul _
  have hPx : Pb = packed := by
    have h := e3
    unfold Int.ModEq at h
    rwa [Int.emod_eq_of_lt g0 (hBB ▸ g1), Int.emod_eq_of_lt h0 h1] at h

  have d₁ := g2 k (by change k < 128; omega)
  have d₂ := q2 k (by change k < 128; omega)
  change Pb / (bb : ℤ)^k % bb = _ at d₁
  rw [hPx] at d₁
  exact_mod_cast d₁.symm.trans d₂

structure Row where
  step : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  size : ℕ

def ix (s : Row) (i : ℕ) :=
  s.step * (i/4) + (if i%4=0 then s.a else if i%4=1 then s.b else if i%4=2 then s.c else s.d)

def pen (m a : ℕ) := a * (3*a + 2*m - 1) / 2

def res (m : ℕ) (s : Row) := pen m s.a%35

def valid (m : ℕ) (s : Row) :=
  decide (s.a < s.b ∧ s.b < s.c ∧ s.c < s.d ∧ s.d < s.step ∧
    pen m s.b%35 = res m s ∧ pen m s.c%35 = res m s ∧ pen m s.d%35 = res m s ∧
    s.step%35 = 0)

def off (m : ℕ) (s : Row) (i : ℕ) := pen m (ix s i)/35

def seq (m : ℕ) (s : Row) : ℕ → ℕ → ℕ
  | 0, i => if i < s.size then 1 else 0
  | d+1, i =>
    let j := i + 2^d
    if i < s.size then
      seq m s d i + (seq m s d j <<< (12*(off m s j-off m s i)))
    else 0

def group (m : ℕ) (s : Row) := seq m s 12 0 <<< (12*off m s 0)

def compress : Nat → Nat → Nat
  | 0, x => x
  | d+1,x => compress d (x ||| (x >>> (2^d : Nat)))

def stripe (n : Nat) := ((1 <<< (12*n))-1)/4095

def cap := 28571429

def modulus := 58000001

def slot (q : ℕ) := 12*q%modulus

def fold : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => (x &&& ((1 <<< modulus)-1)) ||| fold k (x >>> modulus)

def pairs (y z : ℕ) (carry : ℕ) :=
  let raw := (y * z) &&& ((1 <<< (12*cap))-1)
  let bits := compress 3 (raw ||| (raw >>> 4)) &&& stripe cap
  fold 6 (bits <<< (12*carry))


open Finset

def B : ℕ := 2^12

theorem base_pow (q : ℕ) : B^q = 2^(12*q) := by simp [B,pow_mul]

def val (F : Finset ℕ) : ℕ := ∑ i ∈ F, B^i

private theorem geom (q : ℕ) : 4095 * val (range q) + 1 = B^q := by
  induction q with
  | zero => simp [val]
  | succ q ih =>
    unfold val at *
    rw [sum_range_succ,pow_succ]
    have h : B = 4096 := by decide
    simp only [h] at ih ⊢
    omega

private theorem low (q c : ℕ) (F : Finset ℕ) :
    ∑ i ∈ F, (if i+c < q then B^(i+c) else 0) ≤ val (range q) := by
  rw [← sum_filter]
  let S := F.filter (fun i => i+c < q)
  have e : ∑ j ∈ S.image (fun i => i+c), B^j = ∑ i ∈ S, B^(i+c) :=
    sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)
  rw [← e]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (mem_filter.mp hi).2
  · intros; exact Nat.zero_le _

theorem val_read (F G : Finset ℕ) (c q t : ℕ)
    (hc : G.card ≤ 4095) (ht : t < 12)
    (h : (val F * val G * B^c).testBit (12*q+t) = true) :
    ∃ i ∈ F, ∃ j ∈ G, i+j+c = q := by
  by_contra! bad
  let L := ∑ j ∈ G, ∑ i ∈ F, if i+(j+c) < q then B^(i+(j+c)) else 0
  let U := ∑ j ∈ G, ∑ i ∈ F, if i+(j+c) < q then 0 else B^(i+(j+c))
  have hl : L < B^q := by
    have e := geom q
    have hh : L ≤ G.card * val (range q) := by
      simpa using sum_le_sum (s := G) (fun j _ => low q (j+c) F)
    exact lt_of_le_of_lt (hh.trans (Nat.mul_le_mul_right _ hc)) (by omega)
  have hu : B^(q+1) ∣ U := by
    apply dvd_sum
    intro j hj
    apply dvd_sum
    intro i hi
    split
    · exact dvd_zero _
    · apply pow_dvd_pow
      have := bad i hi j hj
      omega
  have hs : val F * val G * B^c = L + U := by
    unfold val L U
    rw [mul_sum,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [sum_mul,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    split <;> simp [pow_add,mul_assoc]
  have small : L < B^(q+1) := by
    rw [pow_succ,show B=4096 by decide] at *
    omega
  have e : (val F * val G * B^c) % B^(q+1) = L := by
    rw [hs,Nat.add_mod,Nat.mod_eq_zero_of_dvd hu,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt small]
  rw [base_pow (q+1)] at e
  have ee := congrArg (fun z : ℕ => z.testBit (12*q+t)) e
  simp only [Nat.testBit_mod_two_pow,h,show 12*q+t < 12*(q+1) by omega,
    decide_true,Bool.true_and] at ee
  have sm : L < 2^(12*q+t) := by
    rw [base_pow] at hl
    exact hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_eq_false_of_lt sm] at ee
  cases ee

theorem scaled (x q : ℕ) : x <<< (12*q) = x*B^q := by
  rw [Nat.shiftLeft_eq,base_pow]

theorem twice_pen (m a : ℕ) : 2 * pen m a + a = a*(3*a+2*m) := by
  have even : a*(3*a+2*m-1)%2=0 := by
    rcases Nat.even_or_odd a with ⟨k,hk⟩|⟨k,hk⟩
    · rw [hk,add_mul]; omega
    · rw [show 3*a+2*m-1 = 2*(3*k+1+m) by omega]
      rw [← mul_assoc,mul_comm a 2,mul_assoc,Nat.mul_mod_right]
  unfold pen
  rw [Nat.mul_sub, mul_one] at *
  have : a ≤ a*(3*a+2*m) := by
    cases a with
    | zero => simp
    | succ a => exact Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem pen_mono (m : ℕ) : StrictMono (pen m) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h : 2 * pen m (i+1) + (i+1) = (2 * pen m i + i) + (6*i+3+2*m) := by
    rw [twice_pen,twice_pen]
    ring
  omega

theorem ix_res (m : ℕ) (s : Row) (i : ℕ) (hs : valid m s = true) :
    pen m (ix s i) % 35 = res m s := by
  simp only [valid,decide_eq_true_eq] at hs
  obtain ⟨_,_,_,_,hb,hc,hd,ht⟩ := hs
  have periodic (k a : ℕ) : pen m (s.step * k + a) % 35 = pen m a%35 := by
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero ht
    have e : s.step*k+a ≡ a [MOD 35] := by rw [hv,mul_assoc,Nat.ModEq,Nat.mul_add_mod]
    have h := e.mul ((e.mul_left 3).add_right (2*m))
    rw [← twice_pen,← twice_pen,Nat.ModEq] at h
    rw [Nat.ModEq] at e
    omega
  rw [ix,periodic]
  split_ifs <;> first | exact hb | exact hc | exact hd | rfl

theorem ix_mono (m : ℕ) (s : Row) (hs : valid m s = true) : StrictMono (ix s) := by
  simp only [valid,decide_eq_true_eq] at hs
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i % 4 = 3
  · have h' : (i+1)%4 = 0 := by omega
    simp only [ix,h,h',show (i+1)/4 = i/4+1 by omega,Nat.mul_add,Nat.mul_one]
    norm_num
    omega
  · have hh : (i+1)/4 = i/4 := by omega
    simp only [ix,hh]
    split_ifs <;> omega

theorem off_mono (m : ℕ) (s : Row) (hs : valid m s = true) :
    StrictMono (off m s) := by
  intro i j ij
  have e := pen_mono m (ix_mono m s hs ij)
  have := ix_res m s i hs
  have := ix_res m s j hs
  unfold off
  omega

theorem seq_spec (m : ℕ) (s : Row) (d i : ℕ) (hs : valid m s = true) :
    ∃ F : Finset ℕ, seq m s d i * B^(off m s i) = val F ∧ F.card ≤ min (2^d) (s.size-i) ∧
      ∀ t ∈ F, off m s i ≤ t ∧ t < off m s (i+2^d) ∧ ∃ a, pen m a = 35*t+res m s := by
  induction d generalizing i with
  | zero =>
    rw [seq]
    split
    · rename_i h
      have gt := off_mono m s hs (show i < i+1 by omega)
      have eq := ix_res m s i hs
      refine ⟨{off m s i},by simp [val],by simp; omega,?_⟩
      intro t ht
      have := mem_singleton.mp ht
      refine ⟨by omega,by simp only [pow_zero]; omega,ix s i,?_⟩
      unfold off at *
      omega
    · exact ⟨∅,by simp [val],by simp,by simp⟩
  | succ d ih =>
    let j := i+2^d
    have endp : j+2^d = i+2^(d+1) := by dsimp [j]; ring
    rw [seq]
    split
    · rename_i h
      have h : off m s i ≤ off m s j ∧ off m s j ≤ off m s (i+2^(d+1)) := by
        constructor <;> apply (off_mono m s hs).monotone
        · exact Nat.le_add_right _ _
        · rw [←endp]; exact Nat.le_add_right _ _
      obtain ⟨F,he,hn,hf⟩ := ih i
      obtain ⟨G,ge,gn,hg⟩ := ih j
      rw [endp] at hg
      have dis : Disjoint F G := disjoint_left.mpr fun t ht ht' =>
        (not_lt_of_ge (hg t ht').1) (hf t ht).2.1
      refine ⟨F ∪ G,?_,?_,?_⟩
      · rw [scaled,add_mul,mul_assoc,←pow_add,Nat.sub_add_cancel h.1,he,ge]
        exact (sum_union dis).symm
      · rw [card_union_of_disjoint dis,pow_succ]
        dsimp [j] at gn
        omega
      · intro t ht
        rcases mem_union.mp ht with a | a
        · exact ⟨(hf t a).1,lt_of_lt_of_le (hf t a).2.1 h.2,(hf t a).2.2⟩
        · exact ⟨le_trans h.1 (hg t a).1,(hg t a).2⟩
    · exact ⟨∅,by simp [val],by simp,by simp⟩

theorem group_spec (m : ℕ) (s : Row) (hs : valid m s = true) :
    ∃ F : Finset ℕ, group m s = val F ∧ F.card ≤ s.size ∧
      ∀ t ∈ F, ∃ a, pen m a = 35*t+res m s := by
  unfold group
  rw [scaled]
  obtain ⟨F,he,hn,hf⟩ := seq_spec m s 12 0 hs
  exact ⟨F,he,by omega,fun t ht => (hf t ht).2.2⟩

theorem stripe_eq (n : ℕ) : 4095 * stripe n + 1 = B^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : stripe (n+1) = (B^n * 4096 - 1)/4095 := by
      simp only [stripe,Nat.shiftLeft_eq,one_mul,←base_pow,pow_succ]
      rfl
    rw [e,pow_succ]
    change 4095*((B^n * 4096-1)/4095)+1 = B^n*4096
    omega

theorem stripe_bit (q n : ℕ) (h : q < n) : (stripe n).testBit (12*q) = true := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    have e := stripe_eq n
    have f := stripe_eq (n+1)
    rw [pow_succ] at f
    change 4095 * stripe (n+1)+1 = B^n * 4096 at f
    cases q with
    | zero => simp; omega
    | succ q =>
      have hz : stripe (n+1) >>> 12 = stripe n := by
        rw [Nat.shiftRight_eq_div_pow]
        change stripe (n+1)/4096 = stripe n
        omega
      have he := ih q (by omega)
      rw [←hz,Nat.testBit_shiftRight] at he
      rwa [show 12*(q+1) = 12+12*q by omega]

private theorem stripe_only (n k : ℕ) (h : (stripe n).testBit k = true) :
    ∃ q < n, k = 12*q := by
  induction n generalizing k with
  | zero => simp [stripe] at h
  | succ n ih =>
    have e := stripe_eq n
    have f := stripe_eq (n+1)
    rw [pow_succ] at f
    change 4095 * stripe (n+1)+1 = B^n * 4096 at f
    by_cases small : k < 12
    · have hz : stripe (n+1) % 2^12 = 1 := by omega
      have hh := congrArg (fun x : ℕ => x.testBit k) hz
      simp only [Nat.testBit_mod_two_pow,small,decide_true,Bool.true_and,h] at hh
      exact ⟨0,by omega,Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh.symm⟩
    · have hz : stripe (n+1) >>> 12 = stripe n := by
        rw [Nat.shiftRight_eq_div_pow]
        change stripe (n+1)/4096 = stripe n
        omega
      obtain ⟨q,hq,he⟩ := ih (k-12) (by rw [← hz,Nat.testBit_shiftRight,show 12+(k-12)=k by omega]; exact h)
      exact ⟨q+1,by omega,by omega⟩

theorem compress_spec (d x k : ℕ) (h : (compress d x).testBit k = true) :
    ∃ t < 2^d, x.testBit (k+t) = true := by
  induction d generalizing x with
  | zero => exact ⟨0,by decide,by simpa [compress] using h⟩
  | succ d ih =>
    rw [compress] at h
    obtain ⟨t,ht,e⟩ := ih _ h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at e
    rw [pow_succ]
    rcases e with e | e
    · exact ⟨t,by omega,e⟩
    · exact ⟨2^d+t,by omega,by rw [show k+(2^d+t)=2^d+(k+t) by omega];exact e⟩


theorem fold_out (d x k : ℕ) (h : (fold d x).testBit k = true) :
    ∃ i, i ≡ k [MOD modulus] ∧ x.testBit i = true := by
  induction d generalizing x with
  | zero => simp [fold] at h
  | succ d ih =>
    rw [fold,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.testBit_and,Bool.and_eq_true] at h
      exact ⟨k,Nat.ModEq.refl _,h.1⟩
    · obtain ⟨i,hi,hit⟩ := ih _ h
      rw [Nat.testBit_shiftRight] at hit
      exact ⟨modulus+i,by rw [Nat.ModEq,Nat.add_mod_left]; exact hi,hit⟩

private theorem low_test (x i n : ℕ) (h : x.testBit i = true) (hi : i < n) :
    (x &&& ((1 <<< n)-1)).testBit i = true := by
  simp only [Nat.testBit_and,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    h,decide_eq_true hi,Bool.and_self]

theorem fold_in (d x i : ℕ) (hi : i < d*modulus) (h : x.testBit i = true) :
    (fold d x).testBit (i%modulus) = true := by
  induction d generalizing x i with
  | zero => simp at hi
  | succ d ih =>
    rw [fold,Nat.testBit_or,Bool.or_eq_true]
    by_cases small : i < modulus
    · left
      rw [Nat.mod_eq_of_lt small]
      exact low_test _ _ _ h small
    · right
      have hl : i-modulus < d*modulus := by rw [Nat.succ_mul] at hi; omega
      have e : (i-modulus)%modulus = i%modulus := by
        conv_rhs => rw [← show modulus + (i-modulus) = i by omega,Nat.add_mod_left]
      rw [← e]
      exact ih (x >>> modulus) (i-modulus) hl (by rw [Nat.testBit_shiftRight,show modulus+(i-modulus)=i by omega]; exact h)


def Source (m r v : ℕ) : Prop :=
  ∃ F : Finset ℕ, v = val F ∧ F.card ≤ 4095 ∧ ∀ t ∈ F, ∃ a, pen m a = 35*t+r

theorem source_spec (m r : ℕ) (s : Row) (h : valid m s = true ∧ res m s = r ∧ s.size ≤ 4095) :
    Source m r (group m s) := by
  obtain ⟨F,hF,cF,f⟩ := group_spec m s h.1
  rw [← h.2.1]
  exact ⟨F,hF,cF.trans h.2.2,f⟩

def Mask (r v : ℕ) : Prop :=
  ∀ i, v.testBit i = true → ∃ q ≤ cap, 12*q ≡ i [MOD modulus] ∧
    ∃ a b : ℕ, pen 0 a + pen 1 b = 35*q+r

theorem mask_union {r v w : ℕ} (hv : Mask r v) (hw : Mask r w) : Mask r (v ||| w) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (hv i) (hw i)

theorem mask_pair {r s v w : ℕ} (hv : Source 0 r v) (hw : Source 1 s w)
    {t d : ℕ} (hd : d ≤ 1 ∧ r+s = 35*d+t) : Mask t (pairs v w d) := by
  intro i h
  obtain ⟨j,hj,hit⟩ := fold_out _ _ _ h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_and,Bool.and_eq_true] at hit
  obtain ⟨q,hq,e⟩ := stripe_only _ _ hit.2.2
  have je : j = 12*q + 12*d := by omega
  refine ⟨q+d,by omega,by rw [Nat.mul_add,← je];exact hj,?_⟩
  obtain ⟨F,hF,cF,f⟩ := hv
  obtain ⟨G,hG,_,g⟩ := hw
  have extract (a : ℕ) (ha : a < 12)
      (hh : ((v * w) &&& ((1 <<< (12*cap))-1)).testBit (12*q+a) = true) :
      ∃ x y : ℕ, pen 0 x + pen 1 y = 35*(q+d)+t := by
    rw [Nat.testBit_and,Bool.and_eq_true] at hh
    have he := hh.1
    rw [hF,hG,mul_comm] at he
    obtain ⟨l,hl,b,hb,eb⟩ := val_read G F 0 q a cF ha
      (by rw [pow_zero,mul_one]; exact he)
    obtain ⟨y,hy⟩ := g l hl
    obtain ⟨x,hx⟩ := f b hb
    exact ⟨x,y,by omega⟩
  have hraw := hit.2.1
  rw [e] at hraw
  obtain ⟨a,ha,he⟩ := compress_spec _ _ _ hraw
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at he
  rcases he with he|he
  · exact extract a (by omega) he
  · exact extract (a+4) (by omega) (by rw [show 12*q+(a+4) = 4+(12*q+a) by omega]; exact he)

def Rep (n : ℕ) := ∃ x y z : ℕ, 0 < z ∧
  n = x * (3*x - 1) / 2 + y * (3*y + 1) / 2 + Fintype.card (Nat.Partition z)

def shifts (src : ℕ → ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    let p := tab (t+1)
    let u := (35+r-p%35)%35
    let d := (u+p)/35
    if (u+p)%35 == r && d < cap then
      (src u <<< slot d) ||| shifts src r t
    else shifts src r t

theorem recover {src : ℕ → ℕ} (hs : ∀ u, Mask u (src u)) (r i t : ℕ) (ht : t ≤ 127)
    (h : (shifts src r t).testBit i = true) :
    ∃ q < modulus, 12*q ≡ i [MOD modulus] ∧ Rep (35*q+r) := by
  induction t with
  | zero => simp [shifts] at h
  | succ t ih =>
    rw [shifts] at h
    split at h
    · rename_i ok
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      rcases h with ⟨hk,hit⟩|h
      · let u := (35+r-tab (t+1)%35)%35
        let d := (u+tab (t+1))/35
        change (u+tab (t+1))%35 = r ∧ d < cap at ok
        change slot d ≤ i at hk
        obtain ⟨a,ha,hp,x,y,e⟩ := hs u _ hit
        refine ⟨a+d,by unfold cap at ha ok; unfold modulus; omega,?_,x,y,t+1,by omega,?_⟩
        · rw [Nat.mul_add]
          have eq := hp.add (Nat.mod_modEq (12*d) modulus).symm
          change 12*a + 12*d ≡ i-slot d + slot d [MOD modulus] at eq
          rwa [Nat.sub_add_cancel hk] at eq
        · change 35*(a+d)+r = x * (3*x-1)/2 + y * (3*y+1)/2 + partitionVal (t+1)
          rw [tab_eq _ (by omega)]
          unfold pen at e
          simp only [Nat.add_zero,Nat.mul_zero, Nat.mul_one,show 3*y+2-1 = 3*y+1 by omega] at e
          unfold d
          omega
      · exact ih (by omega) h
    · exact ih (by omega) h

def target (r : ℕ) := fold 6 (stripe ((1000000000 - r)/35 + 1) ^^^ stripe (if r=0 then 1 else 0))

def check (src : ℕ → ℕ) (r : ℕ) := (fold 2 (shifts src r 114) &&& target r) == target r

def Covers (r : ℕ) := ∀ q : ℕ, 0 < 35*q+r → 35*q+r ≤ 1000000000 → Rep (35*q+r)

theorem certify {src : ℕ → ℕ} (hs : ∀ u, Mask u (src u)) (r : ℕ)
    (hc : check src r = true) : Covers r := by
  intro q lo hi
  have ht : (target r).testBit (slot q) = true := by
    apply fold_in
    · unfold modulus; omega
    · have ha := stripe_bit q ((1000000000-r)/35+1) (by omega)
      have hb : (stripe (if r=0 then 1 else 0)).testBit (12*q) = false := by
        by_contra! h
        obtain ⟨j,hj,e⟩ := stripe_only (if r=0 then 1 else 0) (12*q) (by simpa using h)
        split at hj <;> omega
      rw [Nat.testBit_xor,ha,hb]
      rfl
  rw [check,beq_iff_eq] at hc
  have hit := congrArg (fun n : ℕ => n.testBit (slot q)) hc
  simp only [Nat.testBit_and,ht,Bool.and_true] at hit
  obtain ⟨i,hi',hf⟩ := fold_out _ _ _ hit
  obtain ⟨a,ha,hp,hr⟩ := recover hs r i 114 (by decide) hf
  have ee : 12*a ≡ 12*q [MOD modulus] := (hp.trans hi').trans (Nat.mod_modEq _ _)
  have eq := (Nat.ModEq.cancel_left_of_coprime (by decide) ee).eq_of_lt_of_lt ha (by unfold modulus;omega)
  exact eq ▸ hr

set_option maxHeartbeats 8000000 in
private noncomputable def left0 : {k : ℕ // k = group 0 ⟨35,0,5,7,12,2952⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left0_spec : Source 0 0 left0.val := by
  rw [left0.property]
  exact source_spec 0 0 ⟨35,0,5,7,12,2952⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left1 : {k : ℕ // k = group 0 ⟨70,1,11,36,46,1476⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left1_spec : Source 0 1 left1.val := by
  rw [left1.property]
  exact source_spec 0 1 ⟨70,1,11,36,46,1476⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left2 : {k : ℕ // k = group 0 ⟨70,13,34,48,69,1475⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left2_spec : Source 0 2 left2.val := by
  rw [left2.property]
  exact source_spec 0 2 ⟨70,13,34,48,69,1475⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left5 : {k : ℕ // k = group 0 ⟨35,2,10,17,30,2951⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left5_spec : Source 0 5 left5.val := by
  rw [left5.property]
  exact source_spec 0 5 ⟨35,2,10,17,30,2951⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left7 : {k : ℕ // k = group 0 ⟨35,14,19,28,33,2950⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left7_spec : Source 0 7 left7.val := by
  rw [left7.property]
  exact source_spec 0 7 ⟨35,14,19,28,33,2950⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left12 : {k : ℕ // k = group 0 ⟨35,3,9,23,24,2952⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left12_spec : Source 0 12 left12.val := by
  rw [left12.property]
  exact source_spec 0 12 ⟨35,3,9,23,24,2952⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left15 : {k : ℕ // k = group 0 ⟨35,15,22,25,32,2951⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left15_spec : Source 0 15 left15.val := by
  rw [left15.property]
  exact source_spec 0 15 ⟨35,15,22,25,32,2951⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left16 : {k : ℕ // k = group 0 ⟨140,6,41,76,111,738⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left16_spec : Source 0 16 left16.val := by
  rw [left16.property]
  exact source_spec 0 16 ⟨140,6,41,76,111,738⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left21 : {k : ℕ // k = group 0 ⟨70,21,26,56,61,1475⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left21_spec : Source 0 21 left21.val := by
  rw [left21.property]
  exact source_spec 0 21 ⟨70,21,26,56,61,1475⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left22 : {k : ℕ // k = group 0 ⟨35,4,8,18,29,2951⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left22_spec : Source 0 22 left22.val := by
  rw [left22.property]
  exact source_spec 0 22 ⟨35,4,8,18,29,2951⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left26 : {k : ℕ // k = group 0 ⟨70,16,31,51,66,1475⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left26_spec : Source 0 26 left26.val := by
  rw [left26.property]
  exact source_spec 0 26 ⟨70,16,31,51,66,1475⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def left30 : {k : ℕ // k = group 0 ⟨70,20,27,55,62,1475⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem left30_spec : Source 0 30 left30.val := by
  rw [left30.property]
  exact source_spec 0 30 ⟨70,20,27,55,62,1475⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right0 : {k : ℕ // k = group 1 ⟨35,0,23,28,30,2950⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right0_spec : Source 1 0 right0.val := by
  rw [right0.property]
  exact source_spec 1 0 ⟨35,0,23,28,30,2950⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right1 : {k : ℕ // k = group 1 ⟨70,24,34,59,69,1475⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right1_spec : Source 1 1 right1.val := by
  rw [right1.property]
  exact source_spec 1 1 ⟨70,24,34,59,69,1475⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right2 : {k : ℕ // k = group 1 ⟨70,1,22,36,57,1476⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right2_spec : Source 1 2 right2.val := by
  rw [right2.property]
  exact source_spec 1 2 ⟨70,1,22,36,57,1476⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right5 : {k : ℕ // k = group 1 ⟨35,5,18,25,33,2950⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right5_spec : Source 1 5 right5.val := by
  rw [right5.property]
  exact source_spec 1 5 ⟨35,5,18,25,33,2950⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right7 : {k : ℕ // k = group 1 ⟨35,2,7,16,21,2952⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right7_spec : Source 1 7 right7.val := by
  rw [right7.property]
  exact source_spec 1 7 ⟨35,2,7,16,21,2952⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right12 : {k : ℕ // k = group 1 ⟨35,11,12,26,32,2950⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right12_spec : Source 1 12 right12.val := by
  rw [right12.property]
  exact source_spec 1 12 ⟨35,11,12,26,32,2950⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right15 : {k : ℕ // k = group 1 ⟨35,3,10,13,20,2952⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right15_spec : Source 1 15 right15.val := by
  rw [right15.property]
  exact source_spec 1 15 ⟨35,3,10,13,20,2952⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right16 : {k : ℕ // k = group 1 ⟨140,29,64,99,134,737⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right16_spec : Source 1 16 right16.val := by
  rw [right16.property]
  exact source_spec 1 16 ⟨140,29,64,99,134,737⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right21 : {k : ℕ // k = group 1 ⟨70,9,14,44,49,1476⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right21_spec : Source 1 21 right21.val := by
  rw [right21.property]
  exact source_spec 1 21 ⟨70,9,14,44,49,1476⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right22 : {k : ℕ // k = group 1 ⟨35,6,17,27,31,2950⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right22_spec : Source 1 22 right22.val := by
  rw [right22.property]
  exact source_spec 1 22 ⟨35,6,17,27,31,2950⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right26 : {k : ℕ // k = group 1 ⟨70,4,19,39,54,1476⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right26_spec : Source 1 26 right26.val := by
  rw [right26.property]
  exact source_spec 1 26 ⟨70,4,19,39,54,1476⟩ (by decide)

set_option maxHeartbeats 8000000 in
private noncomputable def right30 : {k : ℕ // k = group 1 ⟨70,8,15,43,50,1476⟩} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem right30_spec : Source 1 30 right30.val := by
  rw [right30.property]
  exact source_spec 1 30 ⟨70,8,15,43,50,1476⟩ (by decide)


set_option maxHeartbeats 8000000 in
private noncomputable def joined0 : {k : ℕ // k = pairs left0.val right0.val 0 |||
      pairs left5.val right30.val 1 |||
      pairs left30.val right5.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined0_spec : Mask 0 joined0.val := by
  rw [joined0.property]
  exact (mask_union (mask_union (mask_pair left0_spec right0_spec (t := 0) (d := 0) (by decide))
        (mask_pair left5_spec right30_spec (t := 0) (d := 1) (by decide)))
        (mask_pair left30_spec right5_spec (t := 0) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined1 : {k : ℕ // k = pairs left0.val right1.val 0 |||
      pairs left1.val right0.val 0 |||
      pairs left15.val right21.val 1 |||
      pairs left21.val right15.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined1_spec : Mask 1 joined1.val := by
  rw [joined1.property]
  exact (mask_union (mask_union (mask_union (mask_pair left0_spec right1_spec (t := 1) (d := 0) (by decide))
        (mask_pair left1_spec right0_spec (t := 1) (d := 0) (by decide)))
        (mask_pair left15_spec right21_spec (t := 1) (d := 1) (by decide)))
        (mask_pair left21_spec right15_spec (t := 1) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined2 : {k : ℕ // k = pairs left0.val right2.val 0 |||
      pairs left1.val right1.val 0 |||
      pairs left2.val right0.val 0 |||
      pairs left7.val right30.val 1 |||
      pairs left15.val right22.val 1 |||
      pairs left16.val right21.val 1 |||
      pairs left21.val right16.val 1 |||
      pairs left22.val right15.val 1 |||
      pairs left30.val right7.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined2_spec : Mask 2 joined2.val := by
  rw [joined2.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left0_spec right2_spec (t := 2) (d := 0) (by decide))
        (mask_pair left1_spec right1_spec (t := 2) (d := 0) (by decide)))
        (mask_pair left2_spec right0_spec (t := 2) (d := 0) (by decide)))
        (mask_pair left7_spec right30_spec (t := 2) (d := 1) (by decide)))
        (mask_pair left15_spec right22_spec (t := 2) (d := 1) (by decide)))
        (mask_pair left16_spec right21_spec (t := 2) (d := 1) (by decide)))
        (mask_pair left21_spec right16_spec (t := 2) (d := 1) (by decide)))
        (mask_pair left22_spec right15_spec (t := 2) (d := 1) (by decide)))
        (mask_pair left30_spec right7_spec (t := 2) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined3 : {k : ℕ // k = pairs left1.val right2.val 0 |||
      pairs left2.val right1.val 0 |||
      pairs left12.val right26.val 1 |||
      pairs left16.val right22.val 1 |||
      pairs left22.val right16.val 1 |||
      pairs left26.val right12.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined3_spec : Mask 3 joined3.val := by
  rw [joined3.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left1_spec right2_spec (t := 3) (d := 0) (by decide))
        (mask_pair left2_spec right1_spec (t := 3) (d := 0) (by decide)))
        (mask_pair left12_spec right26_spec (t := 3) (d := 1) (by decide)))
        (mask_pair left16_spec right22_spec (t := 3) (d := 1) (by decide)))
        (mask_pair left22_spec right16_spec (t := 3) (d := 1) (by decide)))
        (mask_pair left26_spec right12_spec (t := 3) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined4 : {k : ℕ // k = pairs left2.val right2.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined4_spec : Mask 4 joined4.val := by
  rw [joined4.property]
  exact (mask_pair left2_spec right2_spec (t := 4) (d := 0) (by decide))

set_option maxHeartbeats 8000000 in
private noncomputable def joined5 : {k : ℕ // k = pairs left0.val right5.val 0 |||
      pairs left5.val right0.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined5_spec : Mask 5 joined5.val := by
  rw [joined5.property]
  exact (mask_union (mask_pair left0_spec right5_spec (t := 5) (d := 0) (by decide))
        (mask_pair left5_spec right0_spec (t := 5) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined6 : {k : ℕ // k = pairs left1.val right5.val 0 |||
      pairs left5.val right1.val 0 |||
      pairs left15.val right26.val 1 |||
      pairs left26.val right15.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined6_spec : Mask 6 joined6.val := by
  rw [joined6.property]
  exact (mask_union (mask_union (mask_union (mask_pair left1_spec right5_spec (t := 6) (d := 0) (by decide))
        (mask_pair left5_spec right1_spec (t := 6) (d := 0) (by decide)))
        (mask_pair left15_spec right26_spec (t := 6) (d := 1) (by decide)))
        (mask_pair left26_spec right15_spec (t := 6) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined7 : {k : ℕ // k = pairs left0.val right7.val 0 |||
      pairs left2.val right5.val 0 |||
      pairs left5.val right2.val 0 |||
      pairs left7.val right0.val 0 |||
      pairs left12.val right30.val 1 |||
      pairs left16.val right26.val 1 |||
      pairs left21.val right21.val 1 |||
      pairs left26.val right16.val 1 |||
      pairs left30.val right12.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined7_spec : Mask 7 joined7.val := by
  rw [joined7.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left0_spec right7_spec (t := 7) (d := 0) (by decide))
        (mask_pair left2_spec right5_spec (t := 7) (d := 0) (by decide)))
        (mask_pair left5_spec right2_spec (t := 7) (d := 0) (by decide)))
        (mask_pair left7_spec right0_spec (t := 7) (d := 0) (by decide)))
        (mask_pair left12_spec right30_spec (t := 7) (d := 1) (by decide)))
        (mask_pair left16_spec right26_spec (t := 7) (d := 1) (by decide)))
        (mask_pair left21_spec right21_spec (t := 7) (d := 1) (by decide)))
        (mask_pair left26_spec right16_spec (t := 7) (d := 1) (by decide)))
        (mask_pair left30_spec right12_spec (t := 7) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined8 : {k : ℕ // k = pairs left1.val right7.val 0 |||
      pairs left7.val right1.val 0 |||
      pairs left21.val right22.val 1 |||
      pairs left22.val right21.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined8_spec : Mask 8 joined8.val := by
  rw [joined8.property]
  exact (mask_union (mask_union (mask_union (mask_pair left1_spec right7_spec (t := 8) (d := 0) (by decide))
        (mask_pair left7_spec right1_spec (t := 8) (d := 0) (by decide)))
        (mask_pair left21_spec right22_spec (t := 8) (d := 1) (by decide)))
        (mask_pair left22_spec right21_spec (t := 8) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined9 : {k : ℕ // k = pairs left2.val right7.val 0 |||
      pairs left7.val right2.val 0 |||
      pairs left22.val right22.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined9_spec : Mask 9 joined9.val := by
  rw [joined9.property]
  exact (mask_union (mask_union (mask_pair left2_spec right7_spec (t := 9) (d := 0) (by decide))
        (mask_pair left7_spec right2_spec (t := 9) (d := 0) (by decide)))
        (mask_pair left22_spec right22_spec (t := 9) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined10 : {k : ℕ // k = pairs left5.val right5.val 0 |||
      pairs left15.val right30.val 1 |||
      pairs left30.val right15.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined10_spec : Mask 10 joined10.val := by
  rw [joined10.property]
  exact (mask_union (mask_union (mask_pair left5_spec right5_spec (t := 10) (d := 0) (by decide))
        (mask_pair left15_spec right30_spec (t := 10) (d := 1) (by decide)))
        (mask_pair left30_spec right15_spec (t := 10) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined11 : {k : ℕ // k = pairs left16.val right30.val 1 |||
      pairs left30.val right16.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined11_spec : Mask 11 joined11.val := by
  rw [joined11.property]
  exact (mask_union (mask_pair left16_spec right30_spec (t := 11) (d := 1) (by decide))
        (mask_pair left30_spec right16_spec (t := 11) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined12 : {k : ℕ // k = pairs left0.val right12.val 0 |||
      pairs left5.val right7.val 0 |||
      pairs left7.val right5.val 0 |||
      pairs left12.val right0.val 0 |||
      pairs left21.val right26.val 1 |||
      pairs left26.val right21.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined12_spec : Mask 12 joined12.val := by
  rw [joined12.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left0_spec right12_spec (t := 12) (d := 0) (by decide))
        (mask_pair left5_spec right7_spec (t := 12) (d := 0) (by decide)))
        (mask_pair left7_spec right5_spec (t := 12) (d := 0) (by decide)))
        (mask_pair left12_spec right0_spec (t := 12) (d := 0) (by decide)))
        (mask_pair left21_spec right26_spec (t := 12) (d := 1) (by decide)))
        (mask_pair left26_spec right21_spec (t := 12) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined13 : {k : ℕ // k = pairs left1.val right12.val 0 |||
      pairs left12.val right1.val 0 |||
      pairs left22.val right26.val 1 |||
      pairs left26.val right22.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined13_spec : Mask 13 joined13.val := by
  rw [joined13.property]
  exact (mask_union (mask_union (mask_union (mask_pair left1_spec right12_spec (t := 13) (d := 0) (by decide))
        (mask_pair left12_spec right1_spec (t := 13) (d := 0) (by decide)))
        (mask_pair left22_spec right26_spec (t := 13) (d := 1) (by decide)))
        (mask_pair left26_spec right22_spec (t := 13) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined14 : {k : ℕ // k = pairs left2.val right12.val 0 |||
      pairs left7.val right7.val 0 |||
      pairs left12.val right2.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined14_spec : Mask 14 joined14.val := by
  rw [joined14.property]
  exact (mask_union (mask_union (mask_pair left2_spec right12_spec (t := 14) (d := 0) (by decide))
        (mask_pair left7_spec right7_spec (t := 14) (d := 0) (by decide)))
        (mask_pair left12_spec right2_spec (t := 14) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined15 : {k : ℕ // k = pairs left0.val right15.val 0 |||
      pairs left15.val right0.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined15_spec : Mask 15 joined15.val := by
  rw [joined15.property]
  exact (mask_union (mask_pair left0_spec right15_spec (t := 15) (d := 0) (by decide))
        (mask_pair left15_spec right0_spec (t := 15) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined16 : {k : ℕ // k = pairs left0.val right16.val 0 |||
      pairs left1.val right15.val 0 |||
      pairs left15.val right1.val 0 |||
      pairs left16.val right0.val 0 |||
      pairs left21.val right30.val 1 |||
      pairs left30.val right21.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined16_spec : Mask 16 joined16.val := by
  rw [joined16.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left0_spec right16_spec (t := 16) (d := 0) (by decide))
        (mask_pair left1_spec right15_spec (t := 16) (d := 0) (by decide)))
        (mask_pair left15_spec right1_spec (t := 16) (d := 0) (by decide)))
        (mask_pair left16_spec right0_spec (t := 16) (d := 0) (by decide)))
        (mask_pair left21_spec right30_spec (t := 16) (d := 1) (by decide)))
        (mask_pair left30_spec right21_spec (t := 16) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined17 : {k : ℕ // k = pairs left1.val right16.val 0 |||
      pairs left2.val right15.val 0 |||
      pairs left5.val right12.val 0 |||
      pairs left12.val right5.val 0 |||
      pairs left15.val right2.val 0 |||
      pairs left16.val right1.val 0 |||
      pairs left22.val right30.val 1 |||
      pairs left26.val right26.val 1 |||
      pairs left30.val right22.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined17_spec : Mask 17 joined17.val := by
  rw [joined17.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left1_spec right16_spec (t := 17) (d := 0) (by decide))
        (mask_pair left2_spec right15_spec (t := 17) (d := 0) (by decide)))
        (mask_pair left5_spec right12_spec (t := 17) (d := 0) (by decide)))
        (mask_pair left12_spec right5_spec (t := 17) (d := 0) (by decide)))
        (mask_pair left15_spec right2_spec (t := 17) (d := 0) (by decide)))
        (mask_pair left16_spec right1_spec (t := 17) (d := 0) (by decide)))
        (mask_pair left22_spec right30_spec (t := 17) (d := 1) (by decide)))
        (mask_pair left26_spec right26_spec (t := 17) (d := 1) (by decide)))
        (mask_pair left30_spec right22_spec (t := 17) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined18 : {k : ℕ // k = pairs left2.val right16.val 0 |||
      pairs left16.val right2.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined18_spec : Mask 18 joined18.val := by
  rw [joined18.property]
  exact (mask_union (mask_pair left2_spec right16_spec (t := 18) (d := 0) (by decide))
        (mask_pair left16_spec right2_spec (t := 18) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined19 : {k : ℕ // k = pairs left7.val right12.val 0 |||
      pairs left12.val right7.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined19_spec : Mask 19 joined19.val := by
  rw [joined19.property]
  exact (mask_union (mask_pair left7_spec right12_spec (t := 19) (d := 0) (by decide))
        (mask_pair left12_spec right7_spec (t := 19) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined20 : {k : ℕ // k = pairs left5.val right15.val 0 |||
      pairs left15.val right5.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined20_spec : Mask 20 joined20.val := by
  rw [joined20.property]
  exact (mask_union (mask_pair left5_spec right15_spec (t := 20) (d := 0) (by decide))
        (mask_pair left15_spec right5_spec (t := 20) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined21 : {k : ℕ // k = pairs left0.val right21.val 0 |||
      pairs left5.val right16.val 0 |||
      pairs left16.val right5.val 0 |||
      pairs left21.val right0.val 0 |||
      pairs left26.val right30.val 1 |||
      pairs left30.val right26.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined21_spec : Mask 21 joined21.val := by
  rw [joined21.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left0_spec right21_spec (t := 21) (d := 0) (by decide))
        (mask_pair left5_spec right16_spec (t := 21) (d := 0) (by decide)))
        (mask_pair left16_spec right5_spec (t := 21) (d := 0) (by decide)))
        (mask_pair left21_spec right0_spec (t := 21) (d := 0) (by decide)))
        (mask_pair left26_spec right30_spec (t := 21) (d := 1) (by decide)))
        (mask_pair left30_spec right26_spec (t := 21) (d := 1) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined22 : {k : ℕ // k = pairs left0.val right22.val 0 |||
      pairs left1.val right21.val 0 |||
      pairs left7.val right15.val 0 |||
      pairs left15.val right7.val 0 |||
      pairs left21.val right1.val 0 |||
      pairs left22.val right0.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined22_spec : Mask 22 joined22.val := by
  rw [joined22.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left0_spec right22_spec (t := 22) (d := 0) (by decide))
        (mask_pair left1_spec right21_spec (t := 22) (d := 0) (by decide)))
        (mask_pair left7_spec right15_spec (t := 22) (d := 0) (by decide)))
        (mask_pair left15_spec right7_spec (t := 22) (d := 0) (by decide)))
        (mask_pair left21_spec right1_spec (t := 22) (d := 0) (by decide)))
        (mask_pair left22_spec right0_spec (t := 22) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined23 : {k : ℕ // k = pairs left1.val right22.val 0 |||
      pairs left2.val right21.val 0 |||
      pairs left7.val right16.val 0 |||
      pairs left16.val right7.val 0 |||
      pairs left21.val right2.val 0 |||
      pairs left22.val right1.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined23_spec : Mask 23 joined23.val := by
  rw [joined23.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left1_spec right22_spec (t := 23) (d := 0) (by decide))
        (mask_pair left2_spec right21_spec (t := 23) (d := 0) (by decide)))
        (mask_pair left7_spec right16_spec (t := 23) (d := 0) (by decide)))
        (mask_pair left16_spec right7_spec (t := 23) (d := 0) (by decide)))
        (mask_pair left21_spec right2_spec (t := 23) (d := 0) (by decide)))
        (mask_pair left22_spec right1_spec (t := 23) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined24 : {k : ℕ // k = pairs left2.val right22.val 0 |||
      pairs left12.val right12.val 0 |||
      pairs left22.val right2.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined24_spec : Mask 24 joined24.val := by
  rw [joined24.property]
  exact (mask_union (mask_union (mask_pair left2_spec right22_spec (t := 24) (d := 0) (by decide))
        (mask_pair left12_spec right12_spec (t := 24) (d := 0) (by decide)))
        (mask_pair left22_spec right2_spec (t := 24) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined25 : {k : ℕ // k = pairs left30.val right30.val 1} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined25_spec : Mask 25 joined25.val := by
  rw [joined25.property]
  exact (mask_pair left30_spec right30_spec (t := 25) (d := 1) (by decide))

set_option maxHeartbeats 8000000 in
private noncomputable def joined26 : {k : ℕ // k = pairs left0.val right26.val 0 |||
      pairs left5.val right21.val 0 |||
      pairs left21.val right5.val 0 |||
      pairs left26.val right0.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined26_spec : Mask 26 joined26.val := by
  rw [joined26.property]
  exact (mask_union (mask_union (mask_union (mask_pair left0_spec right26_spec (t := 26) (d := 0) (by decide))
        (mask_pair left5_spec right21_spec (t := 26) (d := 0) (by decide)))
        (mask_pair left21_spec right5_spec (t := 26) (d := 0) (by decide)))
        (mask_pair left26_spec right0_spec (t := 26) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined27 : {k : ℕ // k = pairs left1.val right26.val 0 |||
      pairs left5.val right22.val 0 |||
      pairs left12.val right15.val 0 |||
      pairs left15.val right12.val 0 |||
      pairs left22.val right5.val 0 |||
      pairs left26.val right1.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined27_spec : Mask 27 joined27.val := by
  rw [joined27.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left1_spec right26_spec (t := 27) (d := 0) (by decide))
        (mask_pair left5_spec right22_spec (t := 27) (d := 0) (by decide)))
        (mask_pair left12_spec right15_spec (t := 27) (d := 0) (by decide)))
        (mask_pair left15_spec right12_spec (t := 27) (d := 0) (by decide)))
        (mask_pair left22_spec right5_spec (t := 27) (d := 0) (by decide)))
        (mask_pair left26_spec right1_spec (t := 27) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined28 : {k : ℕ // k = pairs left2.val right26.val 0 |||
      pairs left7.val right21.val 0 |||
      pairs left12.val right16.val 0 |||
      pairs left16.val right12.val 0 |||
      pairs left21.val right7.val 0 |||
      pairs left26.val right2.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined28_spec : Mask 28 joined28.val := by
  rw [joined28.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left2_spec right26_spec (t := 28) (d := 0) (by decide))
        (mask_pair left7_spec right21_spec (t := 28) (d := 0) (by decide)))
        (mask_pair left12_spec right16_spec (t := 28) (d := 0) (by decide)))
        (mask_pair left16_spec right12_spec (t := 28) (d := 0) (by decide)))
        (mask_pair left21_spec right7_spec (t := 28) (d := 0) (by decide)))
        (mask_pair left26_spec right2_spec (t := 28) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined29 : {k : ℕ // k = pairs left7.val right22.val 0 |||
      pairs left22.val right7.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined29_spec : Mask 29 joined29.val := by
  rw [joined29.property]
  exact (mask_union (mask_pair left7_spec right22_spec (t := 29) (d := 0) (by decide))
        (mask_pair left22_spec right7_spec (t := 29) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined30 : {k : ℕ // k = pairs left0.val right30.val 0 |||
      pairs left15.val right15.val 0 |||
      pairs left30.val right0.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined30_spec : Mask 30 joined30.val := by
  rw [joined30.property]
  exact (mask_union (mask_union (mask_pair left0_spec right30_spec (t := 30) (d := 0) (by decide))
        (mask_pair left15_spec right15_spec (t := 30) (d := 0) (by decide)))
        (mask_pair left30_spec right0_spec (t := 30) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined31 : {k : ℕ // k = pairs left1.val right30.val 0 |||
      pairs left5.val right26.val 0 |||
      pairs left15.val right16.val 0 |||
      pairs left16.val right15.val 0 |||
      pairs left26.val right5.val 0 |||
      pairs left30.val right1.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined31_spec : Mask 31 joined31.val := by
  rw [joined31.property]
  exact (mask_union (mask_union (mask_union (mask_union (mask_union (mask_pair left1_spec right30_spec (t := 31) (d := 0) (by decide))
        (mask_pair left5_spec right26_spec (t := 31) (d := 0) (by decide)))
        (mask_pair left15_spec right16_spec (t := 31) (d := 0) (by decide)))
        (mask_pair left16_spec right15_spec (t := 31) (d := 0) (by decide)))
        (mask_pair left26_spec right5_spec (t := 31) (d := 0) (by decide)))
        (mask_pair left30_spec right1_spec (t := 31) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined32 : {k : ℕ // k = pairs left2.val right30.val 0 |||
      pairs left16.val right16.val 0 |||
      pairs left30.val right2.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined32_spec : Mask 32 joined32.val := by
  rw [joined32.property]
  exact (mask_union (mask_union (mask_pair left2_spec right30_spec (t := 32) (d := 0) (by decide))
        (mask_pair left16_spec right16_spec (t := 32) (d := 0) (by decide)))
        (mask_pair left30_spec right2_spec (t := 32) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined33 : {k : ℕ // k = pairs left7.val right26.val 0 |||
      pairs left12.val right21.val 0 |||
      pairs left21.val right12.val 0 |||
      pairs left26.val right7.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined33_spec : Mask 33 joined33.val := by
  rw [joined33.property]
  exact (mask_union (mask_union (mask_union (mask_pair left7_spec right26_spec (t := 33) (d := 0) (by decide))
        (mask_pair left12_spec right21_spec (t := 33) (d := 0) (by decide)))
        (mask_pair left21_spec right12_spec (t := 33) (d := 0) (by decide)))
        (mask_pair left26_spec right7_spec (t := 33) (d := 0) (by decide)))

set_option maxHeartbeats 8000000 in
private noncomputable def joined34 : {k : ℕ // k = pairs left12.val right22.val 0 |||
      pairs left22.val right12.val 0} := by
  refine ⟨?_, ?_⟩
  case refine_2 => conv => rhs; whnf

private theorem joined34_spec : Mask 34 joined34.val := by
  rw [joined34.property]
  exact (mask_union (mask_pair left12_spec right22_spec (t := 34) (d := 0) (by decide))
        (mask_pair left22_spec right12_spec (t := 34) (d := 0) (by decide)))


private noncomputable def catalog (u : ℕ) : ℕ :=
  if u < 35 then
    [joined0.val, joined1.val, joined2.val, joined3.val, joined4.val,
     joined5.val, joined6.val, joined7.val, joined8.val, joined9.val,
     joined10.val, joined11.val, joined12.val, joined13.val, joined14.val,
     joined15.val, joined16.val, joined17.val, joined18.val, joined19.val,
     joined20.val, joined21.val, joined22.val, joined23.val, joined24.val,
     joined25.val, joined26.val, joined27.val, joined28.val, joined29.val,
     joined30.val, joined31.val, joined32.val, joined33.val, joined34.val].getD u 0
  else 0

set_option maxHeartbeats 2000000 in
private theorem catalog_spec (u : ℕ) : Mask u (catalog u) := by
  by_cases hu : u < 35
  · interval_cases u
    · exact joined0_spec
    · exact joined1_spec
    · exact joined2_spec
    · exact joined3_spec
    · exact joined4_spec
    · exact joined5_spec
    · exact joined6_spec
    · exact joined7_spec
    · exact joined8_spec
    · exact joined9_spec
    · exact joined10_spec
    · exact joined11_spec
    · exact joined12_spec
    · exact joined13_spec
    · exact joined14_spec
    · exact joined15_spec
    · exact joined16_spec
    · exact joined17_spec
    · exact joined18_spec
    · exact joined19_spec
    · exact joined20_spec
    · exact joined21_spec
    · exact joined22_spec
    · exact joined23_spec
    · exact joined24_spec
    · exact joined25_spec
    · exact joined26_spec
    · exact joined27_spec
    · exact joined28_spec
    · exact joined29_spec
    · exact joined30_spec
    · exact joined31_spec
    · exact joined32_spec
    · exact joined33_spec
    · exact joined34_spec
  · simp [catalog,hu,Mask]


private def ok0 : PLift (Covers 0) := ⟨certify catalog_spec 0 (by decide +kernel)⟩
private def ok1 : PLift (Covers 1) := ⟨certify catalog_spec 1 (by decide +kernel)⟩
private def ok2 : PLift (Covers 2) := ⟨certify catalog_spec 2 (by decide +kernel)⟩
private def ok3 : PLift (Covers 3) := ⟨certify catalog_spec 3 (by decide +kernel)⟩
private def ok4 : PLift (Covers 4) := ⟨certify catalog_spec 4 (by decide +kernel)⟩
private def ok5 : PLift (Covers 5) := ⟨certify catalog_spec 5 (by decide +kernel)⟩
private def ok6 : PLift (Covers 6) := ⟨certify catalog_spec 6 (by decide +kernel)⟩
private def ok7 : PLift (Covers 7) := ⟨certify catalog_spec 7 (by decide +kernel)⟩
private def ok8 : PLift (Covers 8) := ⟨certify catalog_spec 8 (by decide +kernel)⟩
private def ok9 : PLift (Covers 9) := ⟨certify catalog_spec 9 (by decide +kernel)⟩
private def ok10 : PLift (Covers 10) := ⟨certify catalog_spec 10 (by decide +kernel)⟩
private def ok11 : PLift (Covers 11) := ⟨certify catalog_spec 11 (by decide +kernel)⟩
private def ok12 : PLift (Covers 12) := ⟨certify catalog_spec 12 (by decide +kernel)⟩
private def ok13 : PLift (Covers 13) := ⟨certify catalog_spec 13 (by decide +kernel)⟩
private def ok14 : PLift (Covers 14) := ⟨certify catalog_spec 14 (by decide +kernel)⟩
private def ok15 : PLift (Covers 15) := ⟨certify catalog_spec 15 (by decide +kernel)⟩
private def ok16 : PLift (Covers 16) := ⟨certify catalog_spec 16 (by decide +kernel)⟩
private def ok17 : PLift (Covers 17) := ⟨certify catalog_spec 17 (by decide +kernel)⟩
private def ok18 : PLift (Covers 18) := ⟨certify catalog_spec 18 (by decide +kernel)⟩
private def ok19 : PLift (Covers 19) := ⟨certify catalog_spec 19 (by decide +kernel)⟩
private def ok20 : PLift (Covers 20) := ⟨certify catalog_spec 20 (by decide +kernel)⟩
private def ok21 : PLift (Covers 21) := ⟨certify catalog_spec 21 (by decide +kernel)⟩
private def ok22 : PLift (Covers 22) := ⟨certify catalog_spec 22 (by decide +kernel)⟩
private def ok23 : PLift (Covers 23) := ⟨certify catalog_spec 23 (by decide +kernel)⟩
private def ok24 : PLift (Covers 24) := ⟨certify catalog_spec 24 (by decide +kernel)⟩
private def ok25 : PLift (Covers 25) := ⟨certify catalog_spec 25 (by decide +kernel)⟩
private def ok26 : PLift (Covers 26) := ⟨certify catalog_spec 26 (by decide +kernel)⟩
private def ok27 : PLift (Covers 27) := ⟨certify catalog_spec 27 (by decide +kernel)⟩
private def ok28 : PLift (Covers 28) := ⟨certify catalog_spec 28 (by decide +kernel)⟩
private def ok29 : PLift (Covers 29) := ⟨certify catalog_spec 29 (by decide +kernel)⟩
private def ok30 : PLift (Covers 30) := ⟨certify catalog_spec 30 (by decide +kernel)⟩
private def ok31 : PLift (Covers 31) := ⟨certify catalog_spec 31 (by decide +kernel)⟩
private def ok32 : PLift (Covers 32) := ⟨certify catalog_spec 32 (by decide +kernel)⟩
private def ok33 : PLift (Covers 33) := ⟨certify catalog_spec 33 (by decide +kernel)⟩
private def ok34 : PLift (Covers 34) := ⟨certify catalog_spec 34 (by decide +kernel)⟩

set_option maxHeartbeats 1800000 in
private theorem all (r : ℕ) (hr : r < 35) : Covers r := by
  interval_cases r
  · exact ok0.down
  · exact ok1.down
  · exact ok2.down
  · exact ok3.down
  · exact ok4.down
  · exact ok5.down
  · exact ok6.down
  · exact ok7.down
  · exact ok8.down
  · exact ok9.down
  · exact ok10.down
  · exact ok11.down
  · exact ok12.down
  · exact ok13.down
  · exact ok14.down
  · exact ok15.down
  · exact ok16.down
  · exact ok17.down
  · exact ok18.down
  · exact ok19.down
  · exact ok20.down
  · exact ok21.down
  · exact ok22.down
  · exact ok23.down
  · exact ok24.down
  · exact ok25.down
  · exact ok26.down
  · exact ok27.down
  · exact ok28.down
  · exact ok29.down
  · exact ok30.down
  · exact ok31.down
  · exact ok32.down
  · exact ok33.down
  · exact ok34.down

end Pentagonal35

theorem OMA.solution : OMA.R_oeis_a280455_R1.H1 := by
  intro n hn hb
  have h := Pentagonal35.all (n%35) (by omega) (n/35)
    (by rwa [Nat.div_add_mod]) (by rwa [Nat.div_add_mod])
  rw [Nat.div_add_mod] at h
  exact h

