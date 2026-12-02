import OMAReductions.R_oeis_a254680_R1

-- Step oeis-a254680.R1.H1: hypothesis H1 of reduction oeis-a254680.R1
-- Credit: @shingokmg

open OMA.S_oeis_a254680

private def triangular (x : ℕ) : ℕ := x * (x + 1) / 2

private def secondPentagonal (z : ℕ) : ℕ := z * (3 * z + 1) / 2

private def pairSum (y z : ℕ) : ℕ := (2 * y) ^ 2 + secondPentagonal z

private theorem triangular_strictMono : StrictMono triangular := by
  apply strictMono_nat_of_lt_succ
  intro x
  unfold triangular
  rw [show (x + 1) * (x + 1 + 1) = x * (x + 1) + 2 * (x + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide)]
  omega

private theorem le_triangular (x : ℕ) : x ≤ triangular x := by
  cases x with
  | zero => decide
  | succ x =>
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    exact Nat.mul_le_mul_left _ (by omega)

private theorem sq_le_secondPentagonal (z : ℕ) : z ^ 2 ≤ secondPentagonal z := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  nlinarith

-- The bit at index t records whether t is one of the first 180 triangular numbers.
private def triangularBits : ℕ :=
  0x4000000000000000000000000000000000000000000008000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000000000000000000001000000000000000000000000000000000000000000020000000000000000000000000000000000000000000800000000000000000000000000000000000000000040000000000000000000000000000000000000000004000000000000000000000000000000000000000000800000000000000000000000000000000000000000200000000000000000000000000000000000000000100000000000000000000000000000000000000000100000000000000000000000000000000000000000200000000000000000000000000000000000000000800000000000000000000000000000000000000004000000000000000000000000000000000000000040000000000000000000000000000000000000000800000000000000000000000000000000000000020000000000000000000000000000000000000001000000000000000000000000000000000000000100000000000000000000000000000000000000020000000000000000000000000000000000000008000000000000000000000000000000000000004000000000000000000000000000000000000004000000000000000000000000000000000000008000000000000000000000000000000000000020000000000000000000000000000000000000100000000000000000000000000000000000001000000000000000000000000000000000000020000000000000000000000000000000000000800000000000000000000000000000000000040000000000000000000000000000000000004000000000000000000000000000000000000800000000000000000000000000000000000200000000000000000000000000000000000100000000000000000000000000000000000100000000000000000000000000000000000200000000000000000000000000000000000800000000000000000000000000000000004000000000000000000000000000000000040000000000000000000000000000000000800000000000000000000000000000000020000000000000000000000000000000001000000000000000000000000000000000100000000000000000000000000000000020000000000000000000000000000000008000000000000000000000000000000004000000000000000000000000000000004000000000000000000000000000000008000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000020000000000000000000000000000000800000000000000000000000000000040000000000000000000000000000004000000000000000000000000000000800000000000000000000000000000200000000000000000000000000000100000000000000000000000000000100000000000000000000000000000200000000000000000000000000000800000000000000000000000000004000000000000000000000000000040000000000000000000000000000800000000000000000000000000020000000000000000000000000001000000000000000000000000000100000000000000000000000000020000000000000000000000000008000000000000000000000000004000000000000000000000000004000000000000000000000000008000000000000000000000000020000000000000000000000000100000000000000000000000001000000000000000000000000020000000000000000000000000800000000000000000000000040000000000000000000000004000000000000000000000000800000000000000000000000200000000000000000000000100000000000000000000000100000000000000000000000200000000000000000000000800000000000000000000004000000000000000000000040000000000000000000000800000000000000000000020000000000000000000001000000000000000000000100000000000000000000020000000000000000000008000000000000000000004000000000000000000004000000000000000000008000000000000000000020000000000000000000100000000000000000001000000000000000000020000000000000000000800000000000000000040000000000000000004000000000000000000800000000000000000200000000000000000100000000000000000100000000000000000200000000000000000800000000000000004000000000000000040000000000000000800000000000000020000000000000001000000000000000100000000000000020000000000000008000000000000004000000000000004000000000000008000000000000020000000000000100000000000001000000000000020000000000000800000000000040000000000004000000000000800000000000200000000000100000000000100000000000200000000000800000000004000000000040000000000800000000020000000001000000000100000000020000000008000000004000000004000000008000000020000000100000001000000020000000800000040000004000000800000200000100000100000200000800004000040000800020001000100020008004004008020101020844b

private def encodeTriangular (xs : List ℕ) : ℕ :=
  xs.foldr (fun x bits => 2 ^ triangular x ||| bits) 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem triangularBits_eq :
    triangularBits = encodeTriangular (List.range 180) := by
  decide +kernel

private theorem encodeTriangular_testBit (xs : List ℕ) (t : ℕ) :
    (encodeTriangular xs).testBit t = true ↔ ∃ x ∈ xs, triangular x = t := by
  induction xs with
  | nil => simp [encodeTriangular]
  | cons x xs ih =>
    simp only [encodeTriangular, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    change (triangular x = t ∨ (encodeTriangular xs).testBit t = true) ↔ _
    rw [ih]
    constructor
    · rintro (hx | ⟨y, hy, ht⟩)
      · exact ⟨x, Or.inl rfl, hx⟩
      · exact ⟨y, Or.inr hy, ht⟩
    · rintro ⟨y, rfl | hy, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨y, hy, ht⟩

private def pairCheck (m y z : ℕ) : Bool :=
  decide (pairSum y z ≤ m) && triangularBits.testBit (m - pairSum y z)

private theorem pairCheck_spec {m y z : ℕ} (hm : m ≤ 16000) :
    pairCheck m y z = true ↔ ∃ x : ℕ, triangular x + pairSum y z = m := by
  unfold pairCheck
  rw [Bool.and_eq_true_iff, decide_eq_true_eq, triangularBits_eq, encodeTriangular_testBit]
  simp only [List.mem_range]
  constructor
  · rintro ⟨hle, x, _, hx⟩
    exact ⟨x, by omega⟩
  · rintro ⟨x, hx⟩
    have hsmall : x < 180 := by
      by_contra! hlarge
      have ht := triangular_strictMono.monotone hlarge
      have ht₀ : triangular 180 = 16290 := by decide
      omega
    exact ⟨by omega, x, hsmall, by omega⟩

private def countPairs (m : ℕ) : ℕ :=
  ∑ y ∈ Finset.range (m.sqrt / 2 + 1), Nat.count (fun z => pairCheck m y z = true) (m.sqrt + 1)

private theorem countPairs_eq {m : ℕ} (hm : m ≤ 16000) : r m = countPairs m := by
  let pairs := ((Finset.range (m.sqrt / 2 + 1)) ×ˢ (Finset.range (m.sqrt + 1))).filter
    (fun p => pairCheck m p.1 p.2 = true)
  have hpairs : pairs.card = countPairs m := by
    unfold pairs countPairs
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro y _
    rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  rw [← hpairs]
  unfold r
  apply Finset.card_bij (fun p _ => p.2)
  · rintro ⟨x, y, z⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    have hrep : triangular x + pairSum y z = m := by
      simpa only [triangular, pairSum, secondPentagonal, Nat.add_assoc] using h.2
    have hy : 2 * y ≤ m.sqrt := Nat.le_sqrt'.mpr (by unfold pairSum at hrep; omega)
    have hz : z ≤ m.sqrt := Nat.le_sqrt'.mpr (by
      have := sq_le_secondPentagonal z
      unfold pairSum at hrep
      omega)
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, (pairCheck_spec hm).mpr ⟨x, hrep⟩⟩
  · rintro ⟨x, y, z⟩ hx ⟨x', y', z'⟩ hx' heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hx'
    have hrep : triangular x + pairSum y z = m := by
      simpa only [triangular, pairSum, secondPentagonal, Nat.add_assoc] using hx.2
    have hrep' : triangular x' + pairSum y z = m := by
      simpa only [triangular, pairSum, secondPentagonal, Nat.add_assoc] using hx'.2
    exact congrArg (fun a => (a, y, z)) (triangular_strictMono.injective (by omega))
  · rintro ⟨y, z⟩ h
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    obtain ⟨x, hx⟩ := (pairCheck_spec hm).mp h.2
    refine ⟨(x, y, z), ?_, rfl⟩
    have hxle := le_triangular x
    have hroot := Nat.sqrt_le_self m
    have hdiv := Nat.div_le_self m.sqrt 2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩,
      by simpa only [triangular, pairSum, secondPentagonal, Nat.add_assoc] using hx⟩

-- Entry n - 1 is a candidate for exactly n representations. The checks below certify each entry.
private def candidates : Array ℕ := #[
  1, 3, 7, 17, 21, 51, 66, 72, 157, 147,
  121, 136, 246, 297, 332, 367, 402, 506, 547, 577,
  677, 796, 892, 731, 926, 1216, 1116, 976, 1181, 1402,
  1556, 1416, 1507, 1496, 2287, 1622, 1977, 2112, 1942, 2131,
  2017, 2882, 2767, 2501, 3162, 3671, 3097, 3187, 3047, 3762,
  3867, 2952, 4356, 4111, 4826, 5112, 5211, 4811, 4686, 5461,
  4917, 5596, 5406, 5372, 6256, 5346, 6267, 5882, 5176, 7166,
  7572, 8657, 7607, 8146, 8137, 9207, 6802, 8976, 8881, 9431,
  8916, 8661, 9046, 9257, 9376, 10307, 10652, 10432, 10806, 11686,
  10377, 10986, 13116, 12427, 13492, 14212, 12941, 13162, 15122, 15676]

private def candidate (n : ℕ) : ℕ := candidates[n - 1]?.getD 0

private def checkBlock (b : ℕ) : Bool :=
  (List.range' (10 * b + 1) 10).all fun n =>
    let m := candidate n
    decide (0 < m ∧ m ≤ 16000 ∧ countPairs m = n)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem checkBlocks (b : ℕ) (hb : b < 10) : checkBlock b = true := by
  interval_cases b <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a254680_R1.H1 := by
  intro n hmax hn
  let b := (n - 1) / 10
  have hb : b < 10 := by omega
  have hmem : n ∈ List.range' (10 * b + 1) 10 := by
    rw [List.mem_range'_1]
    dsimp [b]
    omega
  have hchecked := List.all_eq_true.mp (checkBlocks b hb) n hmem
  have hcert : 0 < candidate n ∧ candidate n ≤ 16000 ∧ countPairs (candidate n) = n :=
    of_decide_eq_true hchecked
  exact ⟨candidate n, hcert.1, (countPairs_eq hcert.2.1).trans hcert.2.2⟩

