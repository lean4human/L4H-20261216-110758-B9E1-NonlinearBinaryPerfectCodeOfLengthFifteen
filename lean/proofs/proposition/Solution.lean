import Mathlib
import Target

open Finset Function
open scoped BigOperators

abbrev Perfect15.Word (n : ℕ) := Word37196 2 n

def Perfect15.basis {n : ℕ} (i : Fin n) : Perfect15.Word n :=
  fun j ↦ if j = i then 1 else 0

private theorem Perfect15.bit_add_self (b : Fin 2) : b + b = 0 := by
  fin_cases b <;> decide

private theorem Perfect15.word_add_self {n : ℕ} (x : Perfect15.Word n) : x + x = 0 := by
  funext i
  exact Perfect15.bit_add_self (x i)

private theorem Perfect15.bit_flip_of_ne {x y : Fin 2} (h : x ≠ y) : x = y + 1 := by
  fin_cases x <;> fin_cases y <;> first | exact (h rfl).elim | decide

private theorem Perfect15.dist_add_right {n : ℕ} (x y z : Perfect15.Word n) :
    hammingDist (x + z) (y + z) = hammingDist x y := by
  simp [hammingDist, Pi.add_apply]

private theorem Perfect15.dist_add_left {n : ℕ} (x y z : Perfect15.Word n) :
    hammingDist (z + x) (z + y) = hammingDist x y := by
  simpa [add_comm] using Perfect15.dist_add_right x y z

private theorem Perfect15.dist_basis_zero {n : ℕ} (i : Fin n) :
    hammingDist (Perfect15.basis i) 0 = 1 := by
  have heq : Finset.univ.filter (fun j ↦ Perfect15.basis i j ≠ (0 : Perfect15.Word n) j) = {i} := by
    ext j
    by_cases h : j = i <;> simp [Perfect15.basis, h]
  rw [hammingDist, heq, Finset.card_singleton]

private theorem Perfect15.dist_eq_one_imp {n : ℕ} {x y : Perfect15.Word n} (h : hammingDist x y = 1) :
    ∃ i : Fin n, x = y + Perfect15.basis i := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, ?_⟩
  funext j
  have hj : x j ≠ y j ↔ j = i := by
    have hmem := congrArg (fun s : Finset (Fin n) ↦ j ∈ s) hi
    simpa using Iff.of_eq hmem
  by_cases hj' : j = i
  · exact (Perfect15.bit_flip_of_ne (hj.mpr hj')).trans (by simp [Perfect15.basis, hj'])
  · have hh : x j = y j := not_ne_iff.mp fun hn ↦ hj' (hj.mp hn)
    simpa [Perfect15.basis, hj'] using hh

private def Perfect15.parity {n : ℕ} (x : Perfect15.Word n) : Fin 2 :=
  ∑ i, x i

private theorem Perfect15.parity_add {n : ℕ} (x y : Perfect15.Word n) :
    Perfect15.parity (x + y) = Perfect15.parity x + Perfect15.parity y := by
  simp [Perfect15.parity, Finset.sum_add_distrib]

private theorem Perfect15.parity_basis {n : ℕ} (i : Fin n) : Perfect15.parity (Perfect15.basis i) = 1 := by
  simp [Perfect15.parity, Perfect15.basis]

def Perfect15.hamming7 (u : Perfect15.Word 4) : Perfect15.Word 7 :=
  ![u 0, u 1, u 2, u 3, u 0 + u 1 + u 3, u 0 + u 2 + u 3, u 1 + u 2 + u 3]

private theorem Perfect15.hamming7_add (u v : Perfect15.Word 4) : Perfect15.hamming7 (u + v) = Perfect15.hamming7 u + Perfect15.hamming7 v := by
  funext i
  fin_cases i <;> simp [Perfect15.hamming7, Pi.add_apply] <;> abel

private theorem Perfect15.hamming7_weight :
    ∀ u : Perfect15.Word 4, u ≠ 0 → 3 ≤ hammingDist (Perfect15.hamming7 u) 0 := by
  decide

private theorem Perfect15.hamming7_dist (u v : Perfect15.Word 4) (huv : u ≠ v) :
    3 ≤ hammingDist (Perfect15.hamming7 u) (Perfect15.hamming7 v) := by
  rw [← Perfect15.dist_add_right _ _ (Perfect15.hamming7 v), ← Perfect15.hamming7_add, Perfect15.word_add_self]
  apply Perfect15.hamming7_weight
  intro h
  apply huv
  simpa [add_assoc, Perfect15.word_add_self] using congrArg (fun z ↦ z + v) h

def Perfect15.twist (u : Perfect15.Word 4) : Fin 2 := u 0 * u 1

def Perfect15.joined (x y : Perfect15.Word 7) (t : Fin 2) : Perfect15.Word 15 :=
  Fin.append x (Fin.append y (fun _ : Fin 1 ↦ t))

private theorem Perfect15.dist_as_sum {n : ℕ} (x y : Perfect15.Word n) :
    hammingDist x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  exact (Finset.sum_boole (fun i ↦ x i ≠ y i) Finset.univ).symm

private theorem Perfect15.dist_joined (x y x' y' : Perfect15.Word 7) (t t' : Fin 2) :
    hammingDist (Perfect15.joined x y t) (Perfect15.joined x' y' t') =
      hammingDist x x' + hammingDist y y' + (if t ≠ t' then 1 else 0) := by
  simp only [Perfect15.dist_as_sum, Perfect15.joined, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Fin.sum_univ_one, add_assoc]

def Perfect15.encode (input : Perfect15.Word 7 × Perfect15.Word 4) : Perfect15.Word 15 :=
  Perfect15.joined input.1 (input.1 + Perfect15.hamming7 input.2) (Perfect15.parity input.1 + Perfect15.twist input.2)

private theorem Perfect15.dist_bound_y (x x' y y' : Perfect15.Word 7) :
    hammingDist y y' ≤ hammingDist x x' + hammingDist (x + y) (x' + y') := by
  rw [← Perfect15.dist_add_left y y' x]
  have ht := hammingDist_triangle (x + y) (x' + y') (x + y')
  simpa only [Perfect15.dist_add_right, hammingDist_comm x' x, Nat.add_comm] using ht

theorem Perfect15.encode_distance (a b : Perfect15.Word 7 × Perfect15.Word 4) (hab : a ≠ b) :
    3 ≤ hammingDist (Perfect15.encode a) (Perfect15.encode b) := by
  rcases a with ⟨x, u⟩
  rcases b with ⟨y, v⟩
  change 3 ≤ hammingDist (Perfect15.joined x (x + Perfect15.hamming7 u) (Perfect15.parity x + Perfect15.twist u))
    (Perfect15.joined y (y + Perfect15.hamming7 v) (Perfect15.parity y + Perfect15.twist v))
  rw [Perfect15.dist_joined]
  by_cases huv : u = v
  · subst v
    rw [Perfect15.dist_add_right]
    have hxy : x ≠ y := fun heq ↦ hab (by simp [heq])
    have hpos := hammingDist_pos.mpr hxy
    by_cases h1 : hammingDist x y = 1
    · obtain ⟨i, hi⟩ := Perfect15.dist_eq_one_imp h1
      have hp : Perfect15.parity x + Perfect15.twist u ≠ Perfect15.parity y + Perfect15.twist u := by
        rw [hi, Perfect15.parity_add, Perfect15.parity_basis]
        intro heq
        have heq' := add_right_cancel heq
        exact (by decide : (1 : Fin 2) ≠ 0) (add_left_cancel (heq'.trans (add_zero _).symm))
      simp [h1, hp]
    · omega
  · have h7 := Perfect15.hamming7_dist u v huv
    have hbound := Perfect15.dist_bound_y x y (Perfect15.hamming7 u) (Perfect15.hamming7 v)
    omega

theorem Perfect15.encode_injective : Injective Perfect15.encode := by
  intro a b h
  by_contra hab
  simpa [h] using Perfect15.encode_distance a b hab

noncomputable def Perfect15.code : Code37196 2 15 :=
  (Set.finite_range Perfect15.encode).toFinset

private theorem Perfect15.mem_code {w : Perfect15.Word 15} : w ∈ Perfect15.code ↔ ∃ a, Perfect15.encode a = w := by
  exact (Set.finite_range Perfect15.encode).mem_toFinset

private def Perfect15.offset (i : Option (Fin 15)) : Perfect15.Word 15 :=
  i.elim 0 Perfect15.basis

private theorem Perfect15.basis_injective : Injective (@Perfect15.basis 15) := by
  intro i j h
  by_contra hij
  have hh := congrFun h i
  simp [Perfect15.basis, hij] at hh

private theorem Perfect15.offset_injective : Injective Perfect15.offset := by
  intro i j heq
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      change (0 : Perfect15.Word 15) = Perfect15.basis j at heq
      have h := Perfect15.dist_basis_zero j
      simp [← heq] at h
  | some i =>
    cases j with
    | none =>
      change Perfect15.basis i = 0 at heq
      have h := Perfect15.dist_basis_zero i
      simp [heq] at h
    | some j =>
      exact congrArg some (Perfect15.basis_injective heq)

private theorem Perfect15.offset_dist (i : Option (Fin 15)) :
    hammingDist (Perfect15.offset i) 0 ≤ 1 := by
  cases i with
  | none => simp [Perfect15.offset]
  | some i =>
    change hammingDist (Perfect15.basis i) 0 ≤ 1
    rw [Perfect15.dist_basis_zero]

private def Perfect15.ballCover (a : (Perfect15.Word 7 × Perfect15.Word 4) × Option (Fin 15)) : Perfect15.Word 15 :=
  Perfect15.encode a.1 + Perfect15.offset a.2

private theorem Perfect15.ballCover_dist (a : (Perfect15.Word 7 × Perfect15.Word 4) × Option (Fin 15)) :
    hammingDist (Perfect15.ballCover a) (Perfect15.encode a.1) ≤ 1 := by
  unfold Perfect15.ballCover
  calc
    _ = hammingDist (Perfect15.encode a.1 + Perfect15.offset a.2) (Perfect15.encode a.1 + 0) := by rw [add_zero]
    _ ≤ 1 := by rw [Perfect15.dist_add_left]; exact Perfect15.offset_dist a.2

private theorem Perfect15.close_center_unique (y : Perfect15.Word 15) (a b : Perfect15.Word 7 × Perfect15.Word 4)
    (ha : hammingDist y (Perfect15.encode a) ≤ 1) (hb : hammingDist y (Perfect15.encode b) ≤ 1) :
    a = b := by
  by_contra hab
  have h3 := Perfect15.encode_distance a b hab
  have htri := hammingDist_triangle (Perfect15.encode a) y (Perfect15.encode b)
  rw [hammingDist_comm (Perfect15.encode a) y] at htri
  omega

private theorem Perfect15.ballCover_inj : Injective Perfect15.ballCover := by
  rintro ⟨a, i⟩ ⟨b, j⟩ heq
  have ha := Perfect15.ballCover_dist (a, i)
  have hb := Perfect15.ballCover_dist (b, j)
  rw [← heq] at hb
  have hab := Perfect15.close_center_unique (Perfect15.ballCover (a, i)) a b ha hb
  subst b
  change Perfect15.encode a + Perfect15.offset i = Perfect15.encode a + Perfect15.offset j at heq
  exact congrArg (fun k ↦ (a, k)) (Perfect15.offset_injective (add_left_cancel heq))

theorem Perfect15.code_perfect : perfect37196 1 Perfect15.code := by
  classical
  have surj : Surjective Perfect15.ballCover :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Perfect15.ballCover_inj, by
      change Fintype.card (((Fin 7 → Fin 2) × (Fin 4 → Fin 2)) × Option (Fin 15)) =
        Fintype.card (Fin 15 → Fin 2)
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin]
      norm_num⟩).surjective
  intro y
  obtain ⟨⟨a, i⟩, heq⟩ := surj y
  have ha : hammingDist y (Perfect15.encode a) ≤ 1 := heq ▸ Perfect15.ballCover_dist (a, i)
  refine ⟨Perfect15.encode a, ⟨Perfect15.mem_code.mpr ⟨a, rfl⟩, ha⟩, ?_⟩
  rintro w ⟨hw, hwy⟩
  obtain ⟨b, rfl⟩ := Perfect15.mem_code.mp hw
  exact congrArg Perfect15.encode (Perfect15.close_center_unique y b a hwy ha)

private theorem Perfect15.closer_zero_iff {n : ℕ} (x : Perfect15.Word n) (i : Fin n) :
    hammingDist x 0 < hammingDist x (Perfect15.basis i) ↔ x i = 0 := by
  rw [Perfect15.dist_as_sum, Perfect15.dist_as_sum,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ if x k ≠ (0 : Perfect15.Word n) k then 1 else 0)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ if x k ≠ Perfect15.basis i k then 1 else 0)
      (Finset.mem_univ i)]
  have hsum :
      (∑ k ∈ Finset.univ.erase i, if x k ≠ Perfect15.basis i k then 1 else 0 : ℕ) =
        ∑ k ∈ Finset.univ.erase i, if x k ≠ (0 : Perfect15.Word n) k then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [Perfect15.basis, (Finset.mem_erase.mp hk).1]
  rw [hsum, Nat.add_lt_add_iff_right]
  simpa [Perfect15.basis] using (show (if x i ≠ 0 then (1 : ℕ) else 0) <
      (if x i ≠ 1 then 1 else 0) ↔ x i = 0 by
    cases h : x i using Fin.cases with
    | zero => decide
    | succ b =>
      have hb : b = 0 := Subsingleton.elim _ _
      subst b
      decide)

private theorem Perfect15.add_of_zero_isometry {n : ℕ} (g : Perfect15.Word n ≃ Perfect15.Word n)
    (hzero : g 0 = 0) (hd : ∀ x y, hammingDist (g x) (g y) = hammingDist x y)
    (x y : Perfect15.Word n) : g (x + y) = g x + g y := by
  funext j
  obtain ⟨v, hv⟩ := g.surjective (Perfect15.basis j)
  have hdist : hammingDist v 0 = 1 := by
    rw [← hd, hv, hzero, Perfect15.dist_basis_zero]
  obtain ⟨i, hi⟩ := Perfect15.dist_eq_one_imp hdist
  simp only [zero_add] at hi
  subst v
  have hcopy (w : Perfect15.Word n) : g w j = w i := by
    have heq : g w j = 0 ↔ w i = 0 := by
      calc
        _ ↔ hammingDist (g w) (g 0) < hammingDist (g w) (g (Perfect15.basis i)) := by
          rw [hzero, hv, Perfect15.closer_zero_iff]
        _ ↔ _ := by rw [hd, hd, Perfect15.closer_zero_iff]
    have bits (a b : Fin 2) (h : a = 0 ↔ b = 0) : a = b := by
      fin_cases a <;> fin_cases b <;> simp_all
    exact bits _ _ heq
  change g (x + y) j = g x j + g y j
  rw [hcopy, hcopy, hcopy, Pi.add_apply]

private theorem Perfect15.additive_preimage {n : ℕ} (C D : Code37196 2 n)
    (hC : (0 : Perfect15.Word n) ∈ C) (hD : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D)
    (heq : same37196 C D) : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C := by
  obtain ⟨f, hd, hm⟩ := heq
  let g : Perfect15.Word n ≃ Perfect15.Word n := f.trans (Equiv.addRight (f 0))
  have hg (x : Perfect15.Word n) : g x = f x + f 0 := rfl
  have hg0 : g 0 = 0 := Perfect15.word_add_self (f 0)
  have hdist x y : hammingDist (g x) (g y) = hammingDist x y := by
    rw [hg, hg, Perfect15.dist_add_right, hd]
  have hf0 : f 0 ∈ D := (hm 0).mp hC
  intro x hx y hy
  have hsum : g (x + y) ∈ D := by
    rw [Perfect15.add_of_zero_isometry g hg0 hdist, hg, hg]
    exact hD _ (hD _ ((hm x).mp hx) _ hf0) _ (hD _ ((hm y).mp hy) _ hf0)
  have hsum' := hD _ hsum _ hf0
  rw [hg, add_assoc, Perfect15.word_add_self, add_zero] at hsum'
  exact (hm (x + y)).mpr hsum'

private theorem Perfect15.encode_first (a : Perfect15.Word 7 × Perfect15.Word 4) (i : Fin 7) :
    Perfect15.encode a (Fin.castAdd 8 i) = a.1 i := by simp [Perfect15.encode, Perfect15.joined]

private theorem Perfect15.encode_middle (a : Perfect15.Word 7 × Perfect15.Word 4) (i : Fin 7) :
    Perfect15.encode a (Fin.natAdd 7 (Fin.castAdd 1 i)) = a.1 i + Perfect15.hamming7 a.2 i := by
  simp [Perfect15.encode, Perfect15.joined, Pi.add_apply]

private theorem Perfect15.encode_last (a : Perfect15.Word 7 × Perfect15.Word 4) :
    Perfect15.encode a (Fin.natAdd 7 (Fin.natAdd 7 (0 : Fin 1))) = Perfect15.parity a.1 + Perfect15.twist a.2 := by
  unfold Perfect15.encode Perfect15.joined
  rw [Fin.append_right, Fin.append_right]

private theorem Perfect15.code_contains_zero : (0 : Perfect15.Word 15) ∈ Perfect15.code :=
  Perfect15.mem_code.mpr ⟨(0, 0), by decide⟩

private theorem Perfect15.code_breaks_addition :
    ∃ x ∈ Perfect15.code, ∃ y ∈ Perfect15.code, x + y ∉ Perfect15.code := by
  let u : Perfect15.Word 4 := Perfect15.basis 0
  let v : Perfect15.Word 4 := Perfect15.basis 1
  let x := Perfect15.encode ((0 : Perfect15.Word 7), u)
  let y := Perfect15.encode ((0 : Perfect15.Word 7), v)
  refine ⟨x, Perfect15.mem_code.mpr ⟨_, rfl⟩, y, Perfect15.mem_code.mpr ⟨_, rfl⟩, ?_⟩
  intro h
  obtain ⟨⟨a, w⟩, hw⟩ := Perfect15.mem_code.mp h
  have ha : a = 0 := by
    funext i
    simpa only [x, y, Pi.add_apply, Perfect15.encode_first, Pi.zero_apply, zero_add] using
      congrFun hw (Fin.castAdd 8 i)
  subst a
  have hdata (i : Fin 7) : Perfect15.hamming7 w i = Perfect15.hamming7 u i + Perfect15.hamming7 v i := by
    simpa only [x, y, Pi.add_apply, Perfect15.encode_middle, Pi.zero_apply, zero_add] using
      congrFun hw (Fin.natAdd 7 (Fin.castAdd 1 i))
  have hw0 : w 0 = 1 := hdata 0
  have hw1 : w 1 = 1 := hdata 1
  have htw : Perfect15.twist w = 1 := by simp [Perfect15.twist, hw0, hw1]
  have hlast := congrFun hw (Fin.natAdd 7 (Fin.natAdd 7 (0 : Fin 1)))
  have hu : Perfect15.twist u = 0 := by decide
  have hv : Perfect15.twist v = 0 := by decide
  simp only [x, y, Pi.add_apply, Perfect15.encode_last, Perfect15.parity, Pi.zero_apply, sum_const_zero, zero_add,
    htw, hu, hv] at hlast
  exact (by decide : (1 : Fin 2) ≠ 0) hlast

theorem Perfect15.verified : wishpool_target_prop := by
  refine ⟨Perfect15.code, Perfect15.code_perfect, ?_⟩
  intro D _ hD heq
  obtain ⟨x, hx, y, hy, hxy⟩ := Perfect15.code_breaks_addition
  exact hxy (Perfect15.additive_preimage Perfect15.code D Perfect15.code_contains_zero hD heq x hx y hy)

theorem wishpool_solution : wishpool_target_prop := Perfect15.verified
