import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abstract Algebraic, Hamming-Ball, Zero-Covering, and Opposite-Pair Reduction Lemmas on `Q_5`

Formalizes in Lean 4.31.0 (0 `sorry`, 0 `admit`, 0 `native_decide`, standard axioms only):
1. `gram_psd` and `gram_abs_entry_le_diag_max`: every Gram matrix `Q = Rᵀ R / D` is PSD and
   satisfies `|Q[i, j]| ≤ max_r Q[r, r]` (hence `Q[i, j] ≤ max_r Q[r, r]`).
2. `avg_le_of_pointwise`: finite-average upper bound from pointwise upper bound.
3. `offdiag_one_step_lower`: exact finite-`n` one-step flag-algebra off-diagonal lower bound.
4. `opposite_pair_vertex_sum`: for any vertex subset `G ⊆ Q_5` and any coordinate `c : Fin 5`,
   `|{v ∈ G | v c = false}| + |{v ∈ G | v c = true}| = |G|`.
5. `hamming_ball_cap_q5`: **Hamming-Ball Case-2 Vertex-Count Cap (`V ≤ 22`)**:
   if `Z ⊆ (Fin 5 → Bool)` has `≥ 7` vertices in some half-cube `x c = b c` for every `c : Fin 5`,
   then `|Z| ≥ 10` (equivalently `|G| = 32 - |Z| ≤ 22`).
6. `zero_covering_q5`: **Pure-`S_flag` Zero-Covering Inequality on `Q_5`**:
   for any subset `S ⊆ Fin 5` of `r` coordinates and signs `b : Fin 5 → Bool`,
   `∑ c ∈ S, |{z ∈ Z | z c = b c}| + 2^(5 - |S|) ≥ |Z|`.
7. `pairwise_envelope_reduction_q5`: exact `Q_5` Case-2 pairwise `Q_3 → Q_4` envelope algebra.
-/

namespace HypercubeVertexQ5

open Finset

def gramEntry {r nf : ℕ} (R : Fin r → Fin nf → ℚ) (D : ℚ) (i j : Fin nf) : ℚ :=
  (∑ k : Fin r, R k i * R k j) / D

theorem gram_psd {r nf : ℕ} (R : Fin r → Fin nf → ℚ) {D : ℚ} (hD : 0 < D) (x : Fin nf → ℚ) :
    0 ≤ ∑ i : Fin nf, ∑ j : Fin nf, x i * gramEntry R D i j * x j := by
  have hrew :
      (∑ i : Fin nf, ∑ j : Fin nf, x i * gramEntry R D i j * x j)
        = (∑ k : Fin r, (∑ i : Fin nf, R k i * x i) ^ 2) / D := by
    simp only [gramEntry]
    have h1 : ∀ i j : Fin nf,
        x i * ((∑ k : Fin r, R k i * R k j) / D) * x j
          = (∑ k : Fin r, (R k i * x i) * (R k j * x j)) / D := by
      intro i j
      rw [mul_div_assoc', div_mul_eq_mul_div, mul_sum, sum_mul]
      congr 1
      apply sum_congr rfl
      intro k _
      ring
    simp_rw [h1, ← sum_div]
    congr 1
    calc
      ∑ i : Fin nf, ∑ j : Fin nf, ∑ k : Fin r, (R k i * x i) * (R k j * x j)
          = ∑ i : Fin nf, ∑ k : Fin r, ∑ j : Fin nf, (R k i * x i) * (R k j * x j) := by
              apply sum_congr rfl; intro i _; exact sum_comm
      _ = ∑ k : Fin r, ∑ i : Fin nf, ∑ j : Fin nf, (R k i * x i) * (R k j * x j) := sum_comm
      _ = ∑ k : Fin r, (∑ i : Fin nf, R k i * x i) ^ 2 := by
              apply sum_congr rfl; intro k _
              rw [sq, sum_mul]
              apply sum_congr rfl; intro i _
              rw [mul_sum]
  rw [hrew]
  apply div_nonneg _ hD.le
  exact sum_nonneg fun k _ => sq_nonneg _

theorem gram_abs_entry_le_diag_max {r nf : ℕ} (R : Fin r → Fin nf → ℚ) {D K : ℚ} (hD : 0 < D)
    (hdiag : ∀ i : Fin nf, gramEntry R D i i ≤ K) (i j : Fin nf) :
    |gramEntry R D i j| ≤ K := by
  have hi := hdiag i
  have hj := hdiag j
  simp only [gramEntry] at hi hj ⊢
  have hi' : ∑ k : Fin r, R k i * R k i ≤ K * D := (div_le_iff₀ hD).mp hi
  have hj' : ∑ k : Fin r, R k j * R k j ≤ K * D := (div_le_iff₀ hD).mp hj
  have hpos_sum : 2 * (∑ k : Fin r, R k i * R k j) ≤
      (∑ k : Fin r, R k i * R k i) + (∑ k : Fin r, R k j * R k j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [sq_nonneg (R k i - R k j)]
  have hneg_sum : -((∑ k : Fin r, R k i * R k i) + (∑ k : Fin r, R k j * R k j)) ≤
      2 * (∑ k : Fin r, R k i * R k j) := by
    have h0 : 0 ≤ (∑ k : Fin r, R k i * R k i) + (∑ k : Fin r, R k j * R k j)
        + 2 * (∑ k : Fin r, R k i * R k j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun k _ => ?_
      nlinarith [sq_nonneg (R k i + R k j)]
    linarith
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hD]; linarith
  · rw [div_le_iff₀ hD]; linarith

theorem avg_le_of_pointwise {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) (M : ℚ)
    (h : ∀ a : α, f a ≤ M) :
    (∑ a : α, f a) / (Fintype.card α : ℚ) ≤ M := by
  have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos]
  calc
    ∑ a : α, f a ≤ ∑ _a : α, M := sum_le_sum fun a _ => h a
    _ = (Fintype.card α : ℚ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = M * (Fintype.card α : ℚ) := by ring

theorem offdiag_one_step_lower {r nf m : ℕ} (hm : 2 ≤ m)
    (R : Fin r → Fin nf → ℚ) {D K : ℚ} (hD : 0 < D)
    (hdiag : ∀ i : Fin nf, gramEntry R D i i ≤ K)
    (idx : Fin m → Fin nf) :
    -(K / ((m : ℚ) - 1)) ≤
      (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then gramEntry R D (idx a) (idx b) else 0)
        / ((m : ℚ) * ((m : ℚ) - 1)) := by
  have hm1 : (0 : ℚ) < (m : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hm0 : (0 : ℚ) < (m : ℚ) := by
    have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hden : (0 : ℚ) < (m : ℚ) * ((m : ℚ) - 1) := mul_pos hm0 hm1
  have hpsd : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, gramEntry R D (idx a) (idx b) := by
    have hrew :
        (∑ a : Fin m, ∑ b : Fin m, gramEntry R D (idx a) (idx b))
          = (∑ k : Fin r, (∑ a : Fin m, R k (idx a)) ^ 2) / D := by
      simp only [gramEntry, ← Finset.sum_div]
      congr 1
      calc
        ∑ a : Fin m, ∑ b : Fin m, ∑ k : Fin r, R k (idx a) * R k (idx b)
            = ∑ a : Fin m, ∑ k : Fin r, ∑ b : Fin m, R k (idx a) * R k (idx b) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin r, ∑ a : Fin m, ∑ b : Fin m, R k (idx a) * R k (idx b) := Finset.sum_comm
        _ = ∑ k : Fin r, (∑ a : Fin m, R k (idx a)) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    rw [hrew]
    exact div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) hD.le
  have hsplit :
      (∑ a : Fin m, ∑ b : Fin m, gramEntry R D (idx a) (idx b))
        = (∑ a : Fin m, gramEntry R D (idx a) (idx a))
          + (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then gramEntry R D (idx a) (idx b) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl; intro a _
    have hsep :
        ∑ b : Fin m, gramEntry R D (idx a) (idx b)
          = gramEntry R D (idx a) (idx a)
            + ∑ b : Fin m, if a ≠ b then gramEntry R D (idx a) (idx b) else 0 := by
      have := Finset.add_sum_erase Finset.univ (fun b => gramEntry R D (idx a) (idx b)) (Finset.mem_univ a)
      rw [← this]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      apply sum_congr _ (fun _ _ => rfl)
      ext b; simp [ne_comm]
    exact hsep
  have hdiag_sum : ∑ a : Fin m, gramEntry R D (idx a) (idx a) ≤ (m : ℚ) * K := by
    calc
      ∑ a : Fin m, gramEntry R D (idx a) (idx a) ≤ ∑ _a : Fin m, K :=
        sum_le_sum fun a _ => hdiag (idx a)
      _ = (m : ℚ) * K := by simp [Finset.sum_const, nsmul_eq_mul]
  have hoff : -((m : ℚ) * K) ≤
      ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then gramEntry R D (idx a) (idx b) else 0 := by
    linarith
  rw [le_div_iff₀ hden]
  have hmul_eq : -(K / ((m : ℚ) - 1)) * ((m : ℚ) * ((m : ℚ) - 1)) = -((m : ℚ) * K) := by
    field_simp [ne_of_gt hm1]
  linarith

/-- Exact opposite-facet vertex-count partition on `Q_5`:
    for any vertex subset `G ⊆ Q_5` and any coordinate `c : Fin 5`,
    `|{v ∈ G | v c = false}| + |{v ∈ G | v c = true}| = |G|`. -/
theorem opposite_pair_vertex_sum (G : Finset (Fin 5 → Bool)) (c : Fin 5) :
    (G.filter (fun v => v c = false)).card + (G.filter (fun v => v c = true)).card = G.card := by
  have h := Finset.card_filter_add_card_filter_not (s := G) (p := fun v => v c = false)
  have hnot : G.filter (fun v => ¬(v c = false)) = G.filter (fun v => v c = true) := by
    ext v; simp only [Finset.mem_filter]; cases hv : v c <;> simp
  rw [hnot] at h
  exact h

/-- Helper: Hamming weight (number of `true` coordinates) of a vertex `v : Fin 5 → Bool`. -/
def hweight5 (v : Fin 5 → Bool) : ℕ :=
  (Finset.univ.filter (fun c : Fin 5 => v c = true)).card

/-- Number of `false` coordinates of `v : Fin 5 → Bool` equals `5 - hweight5 v`. -/
theorem zero_coords_eq_five_sub_weight (v : Fin 5 → Bool) :
    (Finset.univ.filter (fun c : Fin 5 => v c = false)).card + hweight5 v = 5 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
    (p := fun c => v c = false)
  have hnot : (Finset.univ : Finset (Fin 5)).filter (fun c => ¬(v c = false)) =
      (Finset.univ : Finset (Fin 5)).filter (fun c => v c = true) := by
    ext c; simp only [Finset.mem_filter]; cases hv : v c <;> simp
  rw [hnot] at h
  simpa [hweight5] using h

/-- There is exactly 1 vertex of Hamming weight 0 and 5 vertices of Hamming weight 1 in `Q_5`. -/
theorem q5_weight0_card :
    ((Finset.univ : Finset (Fin 5 → Bool)).filter (fun v => hweight5 v = 0)).card = 1 := by
  decide

theorem q5_weight1_card :
    ((Finset.univ : Finset (Fin 5 → Bool)).filter (fun v => hweight5 v = 1)).card = 5 := by
  decide

/-- **Hamming-Ball Case-2 Vertex-Count Cap (`V ≤ 22`) on `Q_5`**:
    Let `Z ⊆ Q_5` be the set of missing vertices (`0`-vertices) of a Case-2 coloring where every
    `Out` facet has `pop ≤ 9` (equivalently `≥ 7` zeros). Flipping coordinates so that for every
    `c : Fin 5` the `x c = false` half-cube contains `≥ 7` elements of `Z`, we prove `|Z| ≥ 10`
    (so the number of `1`-vertices satisfies `V = 32 - |Z| ≤ 22`). -/
theorem hamming_ball_cap_q5 (Z : Finset (Fin 5 → Bool)) (b : Fin 5 → Bool)
    (h7 : ∀ c : Fin 5, 7 ≤ (Z.filter (fun z => z c = b c)).card) :
    10 ≤ Z.card := by
  -- Flip coordinates by `b` via the involution `flip v c = xor (v c) (b c)`
  let flip : (Fin 5 → Bool) → (Fin 5 → Bool) := fun v c => xor (v c) (b c)
  have hflip_inv : Function.Involutive flip := by
    intro v; funext c; simp [flip]
  let Z' : Finset (Fin 5 → Bool) := Z.image flip
  have hcard : Z'.card = Z.card := Finset.card_image_of_injective Z hflip_inv.injective
  -- In Z', every coordinate c has >= 7 elements with z' c = false
  have h7' : ∀ c : Fin 5, 7 ≤ (Z'.filter (fun z => z c = false)).card := by
    intro c
    have himg : (Z.filter (fun z => z c = b c)).image flip = Z'.filter (fun z => z c = false) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Z']
      constructor
      · rintro ⟨z, ⟨hz, hzc⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, by simp [flip, hzc]⟩
      · rintro ⟨⟨z, hz, rfl⟩, huc⟩
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        cases hz_c : z c <;> cases hb_c : b c <;> simp_all [flip]
    rw [← himg, Finset.card_image_of_injective _ hflip_inv.injective]
    exact h7 c
  -- Double count incidences (z ∈ Z', c ∈ Fin 5) with z c = false: LHS >= 5 * 7 = 35
  have hlower : 35 ≤ ∑ z ∈ Z', (5 - hweight5 z) := by
    have hsum_c : 35 ≤ ∑ c : Fin 5, (Z'.filter (fun z => z c = false)).card := by
      calc
        35 = ∑ _c : Fin 5, 7 := by decide
        _ ≤ ∑ c : Fin 5, (Z'.filter (fun z => z c = false)).card :=
          Finset.sum_le_sum fun c _ => h7' c
    have hswap : (∑ c : Fin 5, (Z'.filter (fun z => z c = false)).card)
        = ∑ z ∈ Z', (Finset.univ.filter (fun c : Fin 5 => z c = false)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hterm : ∀ z ∈ Z', (Finset.univ.filter (fun c : Fin 5 => z c = false)).card = 5 - hweight5 z := by
      intro z _
      have hz := zero_coords_eq_five_sub_weight z
      omega
    rw [hswap] at hsum_c
    simpa [Finset.sum_congr rfl hterm] using hsum_c
  -- Upper bound on ∑_{z ∈ Z'} (5 - hweight5 z):
  -- Split Z' into weight 0 (<= 1 vertex), weight 1 (<= 5 vertices), and weight >= 2
  let Z0 := Z'.filter (fun z => hweight5 z = 0)
  let Z1 := Z'.filter (fun z => hweight5 z = 1)
  let Z2 := Z'.filter (fun z => 2 ≤ hweight5 z)
  have hZ0_le : Z0.card ≤ 1 := by
    calc Z0.card ≤ ((Finset.univ : Finset (Fin 5 → Bool)).filter (fun v => hweight5 v = 0)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = 1 := q5_weight0_card
  have hZ1_le : Z1.card ≤ 5 := by
    calc Z1.card ≤ ((Finset.univ : Finset (Fin 5 → Bool)).filter (fun v => hweight5 v = 1)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = 5 := q5_weight1_card
  -- Every z in Z' has 5 - hweight5 z <= 3 + 2 * 1_{w=0} + 1 * 1_{w=1}!
  have hpt : ∀ z ∈ Z', 5 - hweight5 z ≤
      3 + (if hweight5 z = 0 then 2 else 0) + (if hweight5 z = 1 then 1 else 0) := by
    intro z _
    by_cases h0 : hweight5 z = 0
    · simp [h0]
    · by_cases h1 : hweight5 z = 1
      · simp [h1]
      · simp only [h0, h1, ↓reduceIte, add_zero]; omega
  have hupper : ∑ z ∈ Z', (5 - hweight5 z) ≤ 3 * Z'.card + 2 * Z0.card + Z1.card := by
    calc
      ∑ z ∈ Z', (5 - hweight5 z)
          ≤ ∑ z ∈ Z', (3 + (if hweight5 z = 0 then 2 else 0) + (if hweight5 z = 1 then 1 else 0)) :=
            Finset.sum_le_sum hpt
      _ = (∑ _z ∈ Z', 3) + (∑ z ∈ Z', if hweight5 z = 0 then 2 else 0)
            + (∑ z ∈ Z', if hweight5 z = 1 then 1 else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ = 3 * Z'.card + 2 * Z0.card + Z1.card := by
            simp [Z0, Z1, Finset.sum_ite, Finset.sum_const, mul_comm]
  omega

/-- For any subset of coordinates `S ⊆ Fin 5`, exactly `2^(5 - |S|)` vertices of `Q_5` satisfy
    `∀ c ∈ S, z c = true` (checked directly by kernel `decide` over all `32` subsets `S`). -/
private theorem q5_fixed_coords_card :
    ∀ S : Finset (Fin 5),
      ((Finset.univ : Finset (Fin 5 → Bool)).filter (fun z => ∀ c ∈ S, z c = true)).card
        = 2 ^ (5 - S.card) := by
  decide

/-- **Pure-`S_flag` Zero-Covering Inequality on `Q_5`**:
    For any subset `Z ⊆ Q_5`, any subset of coordinates `S ⊆ Fin 5`, and signs `b : Fin 5 → Bool`,
    every element of `Z` not covered by `⋃_{c ∈ S} {z | z c = b c}` satisfies `∀ c ∈ S, z c = !b c`,
    of which there are exactly `2^(5 - |S|)` vertices in `Q_5`. Hence:
      `|Z| ≤ (∑ c ∈ S, |{z ∈ Z | z c = b c}|) + 2^(5 - |S|)`. -/
theorem zero_covering_q5 (Z : Finset (Fin 5 → Bool)) (S : Finset (Fin 5)) (b : Fin 5 → Bool) :
    Z.card ≤ (∑ c ∈ S, (Z.filter (fun z => z c = b c)).card) + 2 ^ (5 - S.card) := by
  let uncov := Z.filter (fun z => ∀ c ∈ S, z c ≠ b c)
  let cov := Z.filter (fun z => ∃ c ∈ S, z c = b c)
  have hpart : cov.card + uncov.card = Z.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Z) (p := fun z => ∃ c ∈ S, z c = b c)
    have hnot : Z.filter (fun z => ¬∃ c ∈ S, z c = b c) = uncov := by
      ext z; simp [uncov]
    rw [hnot] at h
    exact h
  have hcov_sub : cov ⊆ S.biUnion (fun c => Z.filter (fun z => z c = b c)) := by
    intro z hz
    simp only [cov, Finset.mem_filter, Finset.mem_biUnion] at hz ⊢
    rcases hz with ⟨hzZ, c, hcS, hzc⟩
    exact ⟨c, hcS, hzZ, hzc⟩
  have hcov_le : cov.card ≤ ∑ c ∈ S, (Z.filter (fun z => z c = b c)).card :=
    le_trans (Finset.card_le_card hcov_sub) Finset.card_biUnion_le
  -- Bound uncov.card <= 2^(5 - S.card) via the coordinate-flip involution `flip z c = xor (z c) (b c)`
  let flip : (Fin 5 → Bool) → (Fin 5 → Bool) := fun v c => xor (v c) (b c)
  have hflip_inv : Function.Involutive flip := by
    intro v; funext c; simp [flip]
  have hsub_fixed : uncov.image flip ⊆
      (Finset.univ : Finset (Fin 5 → Bool)).filter (fun z => ∀ c ∈ S, z c = true) := by
    intro u hu
    simp only [Finset.mem_image, uncov, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with ⟨z, ⟨_, hzne⟩, rfl⟩
    intro c hc
    have hne := hzne c hc
    cases hzc : z c <;> cases hbc : b c <;> simp_all [flip]
  have huncov_le : uncov.card ≤ 2 ^ (5 - S.card) := by
    calc
      uncov.card = (uncov.image flip).card := (Finset.card_image_of_injective uncov hflip_inv.injective).symm
      _ ≤ ((Finset.univ : Finset (Fin 5 → Bool)).filter (fun z => ∀ c ∈ S, z c = true)).card :=
            Finset.card_le_card hsub_fixed
      _ = 2 ^ (5 - S.card) := q5_fixed_coords_card S
  omega

/-- Exact `Q_5` Case-2 pairwise `Q_3 → Q_4` envelope reduction algebra:
    with `40` `Q_3`-subcubes in `Q_5` (each shared by `2` intersecting `Q_4`-facets),
    summing `(1 / 40) * ((u_i + u_j) / 2) = (u_i + u_j) / 80` over all `mf*(mf-1)/2` unordered pairs
    of `S_flag` facets equals `(1 / 10) * ∑_i ((mf - 1) / 8) * u_i`. -/
theorem pairwise_envelope_reduction_q5 {mf : ℕ} (u : Fin mf → ℚ) :
    (∑ i : Fin mf, ∑ j : Fin mf, if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
      = (∑ i : Fin mf, (((mf : ℚ) - 1) / 8) * u i) / 10 := by
  have h1 : ∀ i j : Fin mf,
      (if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
        + (if (j : ℕ) < (i : ℕ) then (u i + u j) / 80 else 0)
        = (if i ≠ j then (u i + u j) / 80 else 0) := by
    intro i j
    by_cases hlt : (i : ℕ) < (j : ℕ)
    · have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      have hgt : ¬((j : ℕ) < (i : ℕ)) := Nat.not_lt.mpr hlt.le
      simp [hlt, hne, hgt]
    · by_cases hgt : (j : ℕ) < (i : ℕ)
      · have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hgt
        simp [hlt, hne, hgt]
      · have heq : i = j := Fin.ext (by omega)
        simp [heq]
  have hsym :
      (∑ i : Fin mf, ∑ j : Fin mf, if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
        = (∑ i : Fin mf, ∑ j : Fin mf, if (j : ℕ) < (i : ℕ) then (u i + u j) / 80 else 0) := by
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    simp [add_comm]
  have hdouble :
      2 * (∑ i : Fin mf, ∑ j : Fin mf, if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
        = ∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then (u i + u j) / 80 else 0 := by
    calc
      2 * (∑ i : Fin mf, ∑ j : Fin mf, if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
          = (∑ i : Fin mf, ∑ j : Fin mf, if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
            + (∑ i : Fin mf, ∑ j : Fin mf, if (j : ℕ) < (i : ℕ) then (u i + u j) / 80 else 0) := by
              linarith
      _ = ∑ i : Fin mf, ∑ j : Fin mf,
            ((if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
             + (if (j : ℕ) < (i : ℕ) then (u i + u j) / 80 else 0)) := by
              simp_rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then (u i + u j) / 80 else 0 := by
              apply sum_congr rfl; intro i _
              apply sum_congr rfl; intro j _
              exact h1 i j
  have hsum_ne :
      (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then (u i + u j) / 80 else 0)
        = 2 * ((∑ i : Fin mf, (((mf : ℚ) - 1) / 8) * u i) / 10) := by
    have hsplit :
        (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then (u i + u j) / 80 else 0)
          = (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then u i / 80 else 0)
            + (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then u j / 80 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      by_cases h : i ≠ j
      · simp [h]; ring
      · simp [h]
    have hpart :
        (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then u i / 80 else 0)
          = ∑ i : Fin mf, (((mf : ℚ) - 1) * (u i / 80)) := by
      apply sum_congr rfl; intro i _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin mf => i ≠ j)).card = mf - 1 := by
        have hfe : Finset.univ.filter (fun j : Fin mf => i ≠ j) = Finset.univ.erase i := by
          ext j; simp [ne_comm]
        rw [hfe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [hcard]
      have hpos : 1 ≤ mf := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have hpart2 :
        (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then u j / 80 else 0)
          = ∑ i : Fin mf, (((mf : ℚ) - 1) * (u i / 80)) := by
      rw [Finset.sum_comm]
      have heq : (∑ j : Fin mf, ∑ i : Fin mf, if i ≠ j then u j / 80 else 0)
          = ∑ j : Fin mf, ∑ i : Fin mf, if j ≠ i then u j / 80 else 0 := by
        apply sum_congr rfl; intro j _
        apply sum_congr rfl; intro i _
        by_cases h : i ≠ j
        · simp [h, ne_comm.mp h]
        · have h' : ¬(j ≠ i) := fun hji => h (ne_comm.mp hji)
          simp [h, h']
      rw [heq]
      exact hpart
    rw [hsplit, hpart, hpart2, Finset.sum_div, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  linarith

end HypercubeVertexQ5
