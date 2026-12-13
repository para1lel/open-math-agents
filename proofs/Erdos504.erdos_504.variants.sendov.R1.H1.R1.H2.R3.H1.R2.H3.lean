import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2

/-!
# Removing two directions in an empty gap

Based on Sean Hiseman, *The second band of Blumenthal's minimax angle problem*,
Proposition 4.4, https://github.com/SeanHiseman/erdos504-sendov-substitution/blob/main/paper/sendov-substitution.pdf
We allow even as well as odd K and bound the loss directly on each independent set.
-/
-- Credit: @para1lel

namespace SendovGap
open Finset
open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3 (tw_mod)

private def spin (L h x : ℕ) := (x + h) % L
private def turn (L x y : ℕ) := (y + L - x) % L
private def sep (K x y : ℕ) := min (turn K y x) (turn K x y)

private lemma spin_lt {L : ℕ} (hl : 0 < L) (h x : ℕ) : spin L h x < L :=
  Nat.mod_lt _ hl

private lemma spin_inj {L h x y : ℕ} (hx : x < L) (hy : y < L)
    (he : spin L h x = spin L h y) : x = y := by
  have e : x % L = y % L := Nat.ModEq.add_right_cancel' h he
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e

private lemma spin_class (K h x : ℕ) : spin (2*K) h x % K = spin K h (x % K) := by
  unfold spin
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left K 2), Nat.mod_add_mod]

private lemma spin_turn {L x y : ℕ} (hx : x < L) (h : ℕ) :
    turn L (spin L h x) (spin L h y) = turn L x y := by
  have hx' := spin_lt (show 0 < L by omega) h x
  apply Nat.ModEq.add_right_cancel' (spin L h x)
  rw [Nat.sub_add_cancel (by omega : spin L h x ≤ spin L h y + L)]
  have hxmod : spin L h x ≡ x + h [MOD L] := Nat.mod_modEq _ _
  have hymod : spin L h y ≡ y + h [MOD L] := Nat.mod_modEq _ _
  exact (hymod.add_right L).trans (by
    rw [show y + h + L = (y + L - x) + (x + h) by omega]
    exact hxmod.symm.add_left _)

private lemma spin_sep {K x y : ℕ} (hx : x < K) (hy : y < K) (h : ℕ) :
    sep K (spin K h x) (spin K h y) = sep K x y := by
  unfold sep
  rw [spin_turn hx, spin_turn hy]

private lemma mod_pair {L x : ℕ} (hx : x < 2 * L) :
    x % L = if x < L then x else x - L := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega : x ≥ L), Nat.mod_eq_of_lt (by omega)]

private lemma spin_reverse {K x y : ℕ} (hk : 0 < K) (hx : x < 2*K) (hy : y < 2*K)
    (hr : y + K = x ∨ x + K = y) (h : ℕ) :
    spin (2*K) h y + K = spin (2*K) h x ∨ spin (2*K) h x + K = spin (2*K) h y := by
  have ne : spin (2*K) h x ≠ spin (2*K) h y := fun e => by
    have := spin_inj hx hy e
    omega
  have e : x % K = y % K := by
    rcases hr with r | r
    · rw [← r, Nat.add_mod_right]
    · rw [← r, Nat.add_mod_right]
  have xm := spin_lt (by omega : 0 < 2*K) h x
  have ym := spin_lt (by omega : 0 < 2*K) h y
  have eq : spin (2*K) h x % K = spin (2*K) h y % K := by
    rw [spin_class, spin_class, e]
  rw [mod_pair xm, mod_pair ym] at eq
  split_ifs at eq <;> omega

-- The first occupied tick after the gap, if present, becomes zero.
private def shift (K c : ℕ) := if c + 3 ≤ K then K - (c+3) else 2*K - (c+3)

private lemma empty_tail {K c a : ℕ} (hk : 7 ≤ K) (hc : c < K) (ha : a < K)
    (gap : a ≠ c ∧ a ≠ (c+1) % K ∧ a ≠ (c+2) % K) :
    spin K (shift K c) a < K - 3 := by
  rw [mod_pair (by omega : c+1 < 2*K), mod_pair (by omega : c+2 < 2*K)] at gap
  have hs : shift K c < K := by unfold shift; split <;> omega
  unfold spin
  rw [mod_pair (by omega : a + shift K c < 2*K)]
  unfold shift
  split_ifs at * <;> omega

-- Delete the last two ticks of both half circles. No edge uses their predecessor.
private def cut (K x : ℕ) := if x < K then x else x-2

private lemma cut_spec {K x : ℕ} (hk : 7 ≤ K) (hx : x < 2*K) (hg : x % K < K - 3) :
    cut K x < 2*(K-2) ∧ cut K x % (K-2) = x % K := by
  rw [mod_pair hx] at hg
  have h : cut K x < 2*(K-2) := by unfold cut; split_ifs at * <;> omega
  refine ⟨h, ?_⟩
  rw [mod_pair h, mod_pair hx]
  unfold cut
  split_ifs at * <;> omega

private lemma cut_reverse {K x y : ℕ} (hk : 7 ≤ K)
    (hr : y + K = x ∨ x + K = y) (hx : x < 2*K) (hy : y < 2*K) :
    cut K y + (K-2) = cut K x ∨ cut K x + (K-2) = cut K y := by
  unfold cut
  split_ifs <;> omega

private lemma cut_turn {K x y : ℕ} (hk : 7 ≤ K) (hx : x < 2*K) (hy : y < 2*K)
    (gx : x % K < K-3) (gy : y % K < K-3) :
    let a := turn (2*K) x y
    let b := turn (2*(K-2)) (cut K x) (cut K y)
    (2 ≤ a ∧ a ≤ K → 2 ≤ b ∧ b ≤ K-2) ∧
    (K ≤ a ∧ a+2 ≤ 2*K → K-2 ≤ b ∧ b+2 ≤ 2*(K-2)) := by
  have tx := (cut_spec hk hx gx).1
  have ty := (cut_spec hk hy gy).1
  dsimp only [turn]
  rw [tw_mod hx hy, tw_mod tx ty]
  rw [mod_pair hx] at gx
  rw [mod_pair hy] at gy
  unfold cut
  split_ifs at * <;> omega

private lemma linear_sep {L x y : ℕ} (hx : x < L) (hy : y < L) :
    2 ≤ sep L x y ↔ (x+2 ≤ y ∨ y+2 ≤ x) ∧ x+2 ≤ y+L ∧ y+2 ≤ x+L := by
  unfold sep turn
  rw [tw_mod hx hy, tw_mod hy hx, le_min_iff]
  split_ifs <;> omega

/-- Clip an independent set in the old circle. If its last tick was used, neither
zero nor the penultimate tick could occur. Otherwise we discard the preceding
pair, of which at most one was used. In each case the new endpoints are safe. -/
private lemma clip {K : ℕ} (hk : 7 ≤ K) (R : Finset ℕ) (hr : ∀ a ∈ R, a < K)
    (hi : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → 2 ≤ sep K a b) :
    ∃ Y ⊆ R, R.card ≤ Y.card + 1 ∧ (∀ a ∈ Y, a < K-2) ∧
      (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → 2 ≤ sep (K-2) a b) ∧
      ∀ b < K-3, (∀ a ∈ R, 2 ≤ sep K a b) → ∀ a ∈ Y, 2 ≤ sep (K-2) a b := by
  let q := if K-1 ∈ R then K-2 else K-3
  let Y := R.filter (· < q)
  have low : ∀ a ∈ Y, a ∈ R ∧ a < K-2 ∧ (K-1 ∈ R → a ≠ 0) ∧ (a = K-3 → K-1 ∈ R) := by
    intro a ha
    obtain ⟨ha, hq⟩ := mem_filter.mp ha
    have h1 : K-1 ∈ R → a ≠ 0 := by
      intro h e
      have h' := (linear_sep (hr a ha) (hr _ h)).mp (hi a ha _ h (by omega))
      omega
    unfold q at hq
    split at hq <;> exact ⟨ha, by omega, h1, by grind⟩
  have high : ∀ a ∈ R, q ≤ a → a ≤ q+1 := by
    intro a ha hq
    have := hr _ ha
    have hn : K-1 ∉ R → a ≠ K-1 := fun h e => h (e ▸ ha)
    unfold q at hq ⊢
    split_ifs at * with h
    · omega
    · have := hn h
      omega
  refine ⟨Y, filter_subset _ _, ?_, fun a h => (low a h).2.1, ?_, ?_⟩
  · have h : (R.filter fun i => ¬ i < q).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha, hq⟩ := mem_filter.mp ha
      obtain ⟨hb, hr'⟩ := mem_filter.mp hb
      have := high _ ha (by omega)
      have := high _ hb (by omega)
      by_contra ne
      have := (linear_sep (hr _ ha) (hr _ hb)).mp (hi _ ha _ hb ne)
      omega
    have := card_filter_add_card_filter_not (s := R) (· < q)
    unfold Y
    omega
  · intro a ha b hb ne
    obtain ⟨ar, al, a0, ae⟩ := low a ha
    obtain ⟨br, bl, b0, be⟩ := low b hb
    have := (linear_sep (hr _ ar) (hr _ br)).mp (hi _ ar _ br ne)
    apply (linear_sep al bl).mpr
    by_cases h : K-1 ∈ R
    · have := a0 h
      have := b0 h
      omega
    · have := mt ae h
      have := mt be h
      omega
  · intro b hb dis a ha
    obtain ⟨ar, al, _, ae⟩ := low a ha
    have := (linear_sep (hr _ ar) (show b < K by omega)).mp (dis _ ar)
    have b0 : K-1 ∈ R → b ≠ 0 := by
      intro h
      have := (linear_sep (hr _ h) (show b < K by omega)).mp (dis _ h)
      omega
    apply (linear_sep al (by omega : b < K-2)).mpr
    by_cases h : K-1 ∈ R
    · have := b0 h
      omega
    · have := mt ae h
      omega

variable {N : ℕ}

private def sets (K : ℕ) (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)) (v : Fin N) :=
  (((range K).filter (fun i => ∀ w ∈ P, w ≠ v → 2 ≤ sep K i (d v w % K))).powerset.filter
    (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ sep K i j))

private lemma loss {K : ℕ} (hk : 7 ≤ K) (h : ℕ) (P : Finset (Fin N)) (v : Fin N)
    (d d' : Fin N → Fin N → ℕ)
    (hclass : ∀ w ∈ P, w ≠ v → d' v w % (K-2) = spin K h (d v w % K))
    (hbound : ∀ w ∈ P, w ≠ v → d' v w % (K-2) < K-3) :
    (sets K d P v).sup card ≤ (sets (K-2) d' P v).sup card + 1 := by
  apply Finset.sup_le_iff.mpr
  intro X hX
  obtain ⟨hX, hind⟩ := mem_filter.mp hX
  have hx := mem_powerset.mp hX
  have xl (i) (hi : i ∈ X) := mem_range.mp (mem_filter.mp (hx hi)).1
  let R := X.image (spin K h)
  have cr : R.card = X.card := card_image_of_injOn fun i hi j hj => spin_inj (xl i hi) (xl j hj)
  have rl : ∀ a ∈ R, a < K := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact spin_lt (by omega) _ _
  have ri : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → 2 ≤ sep K a b := by
    intro a ha b hb ne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    rw [spin_sep (xl i hi) (xl j hj)]
    exact hind i hi j hj (fun e => ne (congrArg _ e))
  obtain ⟨Y, _, size, yl, yi, ye⟩ := clip hk R rl ri
  have mem : Y ∈ sets (K-2) d' P v := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, yi⟩
    intro i hi
    refine mem_filter.mpr ⟨mem_range.mpr (yl i hi), ?_⟩
    intro w hw ne
    refine ye _ (hbound w hw ne) ?_ i hi
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    rw [hclass w hw ne, spin_sep (xl j hj) (Nat.mod_lt _ (by omega))]
    exact (mem_filter.mp (hx hj)).2 w hw ne
  rw [← cr]
  exact size.trans (Nat.add_le_add_right (Finset.le_sup mem) 1)

end SendovGap

open SendovGap Finset

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2.H3 := by
  intro K M N hM hk d P _ hb hr ht hg
  subst M
  obtain ⟨c, hc, hg⟩ := hg
  let h := shift K c
  let r (x y : Fin N) := spin (2*K) h (d x y)
  let d' (x y : Fin N) := if x = y then 0 else cut K (r x y)
  have rb (x y : Fin N) : r x y < 2*K := spin_lt (by omega) _ _
  have rg (x) (hx : x ∈ P) (y) (hy : y ∈ P) (ne : x ≠ y) : r x y % K < K-3 := by
    unfold r
    rw [spin_class]
    exact empty_tail hk hc (Nat.mod_lt _ (by omega)) (hg x hx y hy ne)
  have de (x y : Fin N) (ne : x ≠ y) : d' x y = cut K (r x y) := if_neg ne
  refine ⟨d', ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    by_cases e : x = y
    · rw [show d' x y = 0 from if_pos e]
      omega
    rw [de _ _ e]
    exact (cut_spec hk (rb x y) (rg x hx y hy e)).1
  · intro x hx y hy ne
    rw [de _ _ ne, de _ _ ne.symm]
    exact cut_reverse hk (spin_reverse (by omega) (hb x hx y hy) (hb y hy x hx)
      (hr x hx y hy ne) h) (rb x y) (rb y x)
  · intro x hx y hy z hz xy yz xz
    have a := cut_turn hk (rb x y) (rb y z) (rg x hx y hy xy) (rg y hy z hz yz)
    have b := cut_turn hk (rb y z) (rb z x) (rg y hy z hz yz) (rg z hz x hx xz.symm)
    have f := cut_turn hk (rb z x) (rb x y) (rg z hz x hx xz.symm) (rg x hx y hy xy)
    have rot (i) (hi : i ∈ P) (j) (hj : j ∈ P) (k : Fin N) :
        turn (2*K) (r i j) (r j k) = turn (2*K) (d i j) (d j k) :=
      spin_turn (hb i hi j hj) h
    dsimp only at a b f ⊢
    rw [rot x hx y hy z] at a
    rw [rot y hy z hz x] at b
    rw [rot z hz x hx y] at f
    rw [de _ _ xy, de _ _ yz, de _ _ xz.symm]
    rcases ht x hx y hy z hz xy yz xz with ⟨a₁,a₂,b₁,b₂,c₁,c₂⟩ | ⟨a₁,a₂,b₁,b₂,c₁,c₂⟩
    · obtain ⟨u,v⟩ := a.1 ⟨a₁,a₂⟩
      obtain ⟨w,s⟩ := b.1 ⟨b₁,b₂⟩
      exact Or.inl ⟨u,v,w,s,f.1 ⟨c₁,c₂⟩⟩
    · obtain ⟨u,v⟩ := a.2 ⟨a₁,a₂⟩
      obtain ⟨w,s⟩ := b.2 ⟨b₁,b₂⟩
      exact Or.inr ⟨u,v,w,s,f.2 ⟨c₁,c₂⟩⟩
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro v hv
    have cls (w) (hw : w ∈ P) (ne : w ≠ v) : d' v w % (K-2) = r v w % K := by
      rw [de _ _ ne.symm]
      exact (cut_spec hk (rb _ _) (rg _ hv _ hw ne.symm)).2
    have e := loss hk h P v d d'
      (fun w hw ne => (cls w hw ne).trans (spin_class _ _ _))
      (fun w hw ne => by rw [cls w hw ne]; exact rg _ hv _ hw ne.symm)
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) e
    rw [Nat.pow_succ'] at p
    exact p
