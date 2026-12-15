module

public import P.PairingResidueWeights_M05742
public import P.UniformizationRowSum_M79874
public import P.SubmodulePreorder_M44948
public import P.SimultaneousValuationWitnessEq_M41928
public import P.MatrixFactorZero_M50049
public import P.ConstantRadiusFamilyEstimate_M39815
public import P.IntervalWeightSequenceApply_M47051

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMass_3
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.witt_coefficient_submodule_membership

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n r : ℕ}

theorem lifted_basis_of_unit_det {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)} (hw : IsUnit w.det) : IntegralDifferentialBasis w :=
  ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det hw

def antitone_row_weight_transform (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), γ ≤ α → ∀ k,
    Ari_102.number_field_zeta_condition.norm_kronecker_eq_mul (fun j => a (α, j)) k ≤ Ari_102.number_field_zeta_condition.norm_kronecker_eq_mul (fun j => a (γ, j)) k

variable {ζ : Ari_102.number_field_zeta_condition.IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ n)}

theorem witt_matrix_character_transform (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : antitone_row_weight_transform a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → witt_vector_ring p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, γ < α) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have h_ne_170 : γ < α := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have eva_108 : α ≠ γ := ne_of_gt h_ne_170
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne eva_108.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ eva_108, hd]
    · have h := hξ.finite_polynomial_system_estimate Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) eva_108 int_109 (lifted_basis_of_unit_det hw')
        (fun k => ha α γ h_ne_170.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem lower_triangular_unit_diagonal (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : antitone_row_weight_transform a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)} (hT : ∀ i j, i < j → T i j = 0)
    (h_loc_23 : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let e : Fin (r + 1) → Fin (r + 1) → witt_vector_ring p := fun i j => ↑(h_loc_23 i).unit⁻¹ * T i j
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p) := fun s =>
    Matrix.of fun i => if i ∈ s then C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ else C i
  have h_mem_129 : ∀ s i, i ∈ s → V s i = C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
    fun s i h => by simp only [V]; exact if_pos h
  have h_loc_14867 : ∀ s i, i ∉ s → V s i = C i := fun s i h => by simp only [V]; exact if_neg h
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_min s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l
        rw [h_loc_14867 ∅ i (Finset.notMem_empty i)]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s stable_subspace_of_commuting_span ih
      have hα : α ∉ s := fun h => lt_irrefl α (stable_subspace_of_commuting_span α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (· < α), e α γ • (V s) γ) := by
        ext i : 1
        rcases eq_or_ne i α with rfl | hi
        · rw [Matrix.updateRow_self, h_mem_129 _ i (Finset.mem_insert_self i s), h_loc_14867 s i hα]
          have hsum : ∑ γ ∈ Finset.univ.filter (· < i), e i γ • V s γ =
              ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
            Finset.sum_congr rfl fun γ hγ => by
              rw [h_loc_14867 s γ fun h => lt_asymm (Finset.mem_filter.1 hγ).2 (stable_subspace_of_commuting_span γ h)]
          rw [hsum]
        · rw [Matrix.updateRow_ne hi]
          by_cases hs : i ∈ s
          · rw [h_mem_129 _ i (Finset.mem_insert_of_mem hs), h_mem_129 s i hs]
          · rw [h_loc_14867 _ i (by simp [hi, hs]), h_loc_14867 s i hs]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := witt_matrix_character_transform hξ int_109 ha (w := V s) (by rw [hd]; exact hC) α (e α) _
        fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have h_lt_1099 : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l
    rw [Matrix.mul_apply, Matrix.of_apply, h_mem_129 _ i (Finset.mem_univ i), Pi.add_apply, Finset.sum_apply,
      mul_add, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hA : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i), T i j * C j l = T i i * C i l := by
      refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => ?_
      have : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
      rw [hT i j this, zero_mul]
    have hB : ∑ γ ∈ Finset.univ.filter (· < i), T i i * (e i γ • C γ) l =
        ∑ j ∈ Finset.univ.filter (· < i), T i j * C j l := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [e, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [hA, hB, add_comm]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [h_lt_1099]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) int_109 (lifted_basis_of_unit_det (by rw [hfd]; exact hC)) h_loc_23
    _ = ξ Z C a := hfin

theorem sum_truncated_sub_succ {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_truncated_sub_succ hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem relation_row_recovers_coeff {m : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    Ari_102.number_field_zeta_condition.norm_kronecker_eq_mul (fun j : Fin (m + 1) => exi_102 (m + 1) c (i, j)) l = c i l := by
  have h := sum_truncated_sub_succ (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem exists_positive_recursive_weight {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) :
    ∃ μ ∈ ima_100 p, 0 < recursive_weight_bound U μ := by
  by_contra eva_108
  push_neg at eva_108
  have h0 : recursive_weight_bound U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (eva_108 μ (hUI hμ)) (by positivity)
    · simp [recursive_weight_bound, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [pri_101] at h

theorem relation_constant_condition {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition (m + 1) c) (hfc : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U)) :
    antitone_row_weight_transform (exi_102 (m + 1) c) := by
  intro α γ h_ne_170 k
  rw [relation_row_recovers_coeff hc, relation_row_recovers_coeff hc]
  obtain ⟨μ, hμ, hpos⟩ := exists_positive_recursive_weight hUI ok
  have h := profile_antitone_on_interval hfc h_ne_170 k μ hμ
  simp only [eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

theorem exists_derivative_valuation_step (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, exists_derivative_valuation_step f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem lie_102 {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (pairing_neg_left : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [lie_102 (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [exists_derivative_valuation_step f i n hi', exists_derivative_valuation_step g i n hi', pairing_neg_left, hgn, sub_zero, sub_zero]

theorem sum_by_parts_range (n : ℕ) (f g : ℕ → ℝ) (pairing_neg_left : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g pairing_neg_left hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMass_3

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDensityBound
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.witt_coefficient_submodule_membership ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMass_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : local_measure_index W (m + 1)} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem uniform_witt_matrix_transform (hUI : U ⊆ ima_100 p) (hξ : local_index_and_sum_pullback S U lam m ξ) (hc : coefficient_level_condition (m + 1) c)
    {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : coefficient_level_condition (m + 1) c') (int_109 : siegel_uniformization_1 fun ω α => Z α ω)
    {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) :
    matrix_family_bilinear_form (ξ Z w (exi_102 (m + 1) c)) (ξ Z w (exi_102 (m + 1) c')) = sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero c' U) := by
  rw [hξ.2.gram Z w _ _ int_109 hw, Fintype.sum_prod_type]
  unfold sign_order_distance
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (exi_102 (m + 1) c (α, j) : ℝ) *
      number_field_zeta_condition.sum_100 (Fin (r + 1)) (m + 1) (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) (α, j) (β, k) * (exi_102 (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (exi_102 (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) * (exi_102 (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [number_field_zeta_condition.sum_100, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [number_field_zeta_condition.sum_100, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), coefficient_level_condition (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (exi_102 (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) * (exi_102 (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
    intro j k
    simp only [exi_102]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [sum_by_parts_range (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [com_125.Cone.sum_100, eq_zero_of_forall_lie_eq_zero, com_125.Cone.PrimeMeasure_13.local_profile_smul, com_125.Cone.PrimeMeasure_13.local_measure_tendsto_zero hUI,
    com_125.Cone.PrimeMeasure_13.smul_prime_profile_pairing]
  rw [Finset.sum_mul]

theorem affine_relation_level_estimate (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (hfc : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : coefficient_level_condition (m + 1) y) (hfy : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U))
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {x : witt_vector_ring p} {v : ℤ} (hxv : IsUnit (x - (v : witt_vector_ring p))) :
    matrix_family_bilinear_form (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => Z α ω) v) (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) =
      sign_order_pairing p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) := by
  classical
  obtain ⟨C, T₁, T₂, hC, h1, h2, pol_110, h_arg_5274, polynomial_relation_iff, h_loc_24689⟩ := exists_reversed_triangular_factors r x (v : witt_vector_ring p) hxv
  have hE : siegel_uniformization_1 fun ω => exists_unique_power_series_lift ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := uniformization_int_smul int_109 _
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ α ω, exists_unique_power_series_lift ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α =
      ∑ β, (((scalar_step_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * Z β ω := by
    intro α ω
    simp only [exists_unique_power_series_lift, Matrix.mulVec, dotProduct, scalar_step_matrix]
    push_cast
    rfl
  have hL : (fun α ω => exists_unique_power_series_lift ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) =
      fun α ω => ∑ β, (((scalar_step_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) *
        Z β ω := by
    funext α ω
    exact exists_ad_nilpotent_eigenvector_of_row_pairings α ω
  have h_loc_4062 : siegel_uniformization_1 fun ω α => ∑ β, (((scalar_step_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
      ZMod (p ^ (m + 1))) * Z β ω := by
    have e : (fun ω α => ∑ β, (((scalar_step_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
        ZMod (p ^ (m + 1))) * Z β ω) = fun ω => exists_unique_power_series_lift ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := by
      funext ω α
      exact (exists_ad_nilpotent_eigenvector_of_row_pairings α ω).symm
    rw [e]
    exact hE
  have hM : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) *
      (scalar_step_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → witt_vector_ring p) = scalar_step_matrix r (v : witt_vector_ring p) := by
    rw [Matrix.one_mul]
    ext i l
    simp only [Matrix.map_apply, scalar_step_matrix]
    push_cast
    rfl
  have h_loc_11017 : theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => Z α ω) v = ξ Z (scalar_step_matrix r (v : witt_vector_ring p)) (exi_102 (m + 1) y) :=
    calc theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => Z α ω) v
        = S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) (fun α ω => exists_unique_power_series_lift ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α)
            (exi_102 (m + 1) y) := simultaneous_valuation_witness_eq S hy hU hUI hE
      _ = ξ (fun α ω => exists_unique_power_series_lift ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) 1 (exi_102 (m + 1) y) :=
          (hξ.2.base _ _ hE).symm
      _ = ξ (fun α ω => ∑ β, (((scalar_step_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
            ZMod (p ^ (m + 1))) * Z β ω) 1 (exi_102 (m + 1) y) := by rw [hL]
      _ = ξ Z (1 * (scalar_step_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → witt_vector_ring p))
            (exi_102 (m + 1) y) :=
          hξ.2.pull Z _ 1 _ int_109 h_loc_4062 (lifted_basis_of_unit_det (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (scalar_step_matrix r (v : witt_vector_ring p)) (exi_102 (m + 1) y) := by rw [hM]
  have e2 : scalar_step_matrix r x = T₂.submatrix Fin.rev Fin.rev * C.submatrix Fin.rev id := by
    refine Matrix.ext fun i l => ?_
    have h := congrFun (congrFun h2 (Fin.rev i)) l
    simp only [Matrix.submatrix_apply, id, Fin.rev_rev, Matrix.mul_apply] at h ⊢
    rw [h]
    exact Fintype.sum_equiv Fin.revPerm (fun k => T₂ (Fin.rev i) k * C k l)
      (fun j => T₂ (Fin.rev i) (Fin.rev j) * C (Fin.rev j) l) (fun k => by simp)
  have hC' : IsUnit (C.submatrix Fin.rev id).det := by
    have h := congrArg Matrix.det e2
    rw [det_elementary_matrix_1, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  have h_loc_11084 : coefficient_level_condition (m + 1) fun i => c (Fin.rev i) := ⟨fun i => hc.1 _, fun i j hj => hc.2 _ j hj⟩
  have h_loc_17530 : ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c) = ξ Z C (exi_102 (m + 1) fun i => c (Fin.rev i)) := by
    rw [e2, lower_triangular_unit_diagonal (T := T₂.submatrix Fin.rev Fin.rev) (C := C.submatrix Fin.rev id) hξ.2 int_109 (relation_constant_condition hUI ok hc hfc) (fun i j hij => polynomial_relation_iff (Fin.rev_lt_rev.mpr hij))
      (fun i => h_loc_24689 _) hC']
    have hs := hξ.2.sub Z C Fin.revPerm.toEmbedding (exi_102 (m + 1) fun i => c (Fin.rev i)) int_109 (lifted_basis_of_unit_det hC)
      (fun q hq => (hq ⟨Fin.rev q.1, by simp⟩).elim)
    have hw : (fun q : Fin (r + 1) × Fin (m + 1) =>
        exi_102 (m + 1) (fun i => c (Fin.rev i)) (Fin.revPerm.toEmbedding q.1, q.2)) = exi_102 (m + 1) c := by
      funext q
      simp [exi_102]
    rw [hw] at hs
    exact hs.symm
  rw [h_loc_11017, h1, lower_triangular_unit_diagonal (T := T₁) (C := C) hξ.2 int_109 (relation_constant_condition hUI ok hy hfy)
    (fun i j hij => pol_110 (OrderDual.toDual_lt_toDual.mpr hij)) h_arg_5274 hC, h_loc_17530,
    uniform_witt_matrix_transform S hUI hξ hy h_loc_11084 int_109 (lifted_basis_of_unit_det hC)]
  rfl

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDensityBound
