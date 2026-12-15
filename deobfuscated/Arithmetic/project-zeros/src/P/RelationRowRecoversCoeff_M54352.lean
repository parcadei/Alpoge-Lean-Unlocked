module
public import P.LieWordBoundOfInjectiveSumElim_M28524
public import P.UniformizationRowSum_M79874
public import P.SimultaneousValuationWitnessEq_M41928
public import P.MatrixFactorZero_M50049
public import P.ConstantRadiusFamilyEstimate_M39815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDensity_3
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n r : ℕ}

def admissible_weight_array (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), α ≤ γ → ∀ k,
    Ari_102.number_field_zeta_condition.norm_kronecker_eq_mul (fun j => a (α, j)) k ≤ Ari_102.number_field_zeta_condition.norm_kronecker_eq_mul (fun j => a (γ, j)) k

variable {ζ : Ari_102.number_field_zeta_condition.IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ n)}

theorem unit_det_character_estimate (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : admissible_weight_array a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → witt_vector_ring p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, α < γ) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have hαγ : α < γ := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have eva_108 : α ≠ γ := ne_of_lt hαγ
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l : 1
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne eva_108.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ eva_108, hd]
    · have h := hξ.finite_polynomial_system_estimate Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) eva_108 int_109
        (ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det hw')
        (fun k => ha α γ hαγ.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem triangular_witt_pullback (hξ : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : admissible_weight_array a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)} (hT : ∀ i j, j < i → T i j = 0)
    (h_loc_23 : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p) := fun s =>
    Matrix.of fun i l => if i ∈ s then
      C i l + ∑ γ ∈ Finset.univ.filter (i < ·), (↑(h_loc_23 i).unit⁻¹ * T i γ) * C γ l else C i l
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_max s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l : 1
        simp [V]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s hmax ih
      have hα : α ∉ s := fun h => lt_irrefl α (hmax α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (α < ·), (↑(h_loc_23 α).unit⁻¹ * T α γ) • (V s) γ) := by
        ext i l : 1
        rcases eq_or_ne i α with rfl | hi
        · simp only [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V,
            Matrix.of_apply, if_neg hα, if_pos (Finset.mem_insert_self i s)]
          congr 1
          apply Finset.sum_congr rfl
          intro γ hγ
          have h_loc_20435 : i < γ := (Finset.mem_filter.1 hγ).2
          have : γ ∉ s := fun h => lt_asymm h_loc_20435 (hmax γ h)
          rw [if_neg this]
        · simp only [Matrix.updateRow_ne hi, V, Matrix.of_apply, Finset.mem_insert, hi, false_or]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := unit_det_character_estimate hξ int_109 ha (w := V s) (by rw [hd]; exact hC) α
        (fun γ => ↑(h_loc_23 α).unit⁻¹ * T α γ) _ fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have h_lt_1099 : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l : 1
    simp only [Matrix.mul_apply, Matrix.of_apply, V, Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·), add_comm]
    congr 1
    · rw [Finset.sum_eq_single_of_mem i (by simp)]
      intro j hj hji
      have : j < i := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hji
      rw [hT i j this, zero_mul]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [h_lt_1099]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) int_109
          (ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det (by                       rw [hfd]; exact hC)) h_loc_23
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

theorem coordinate_profile_mono {a : SignOrderData r} (hra : sign_order_condition_2 p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ ima_100 p, a j k μ ≤ a m k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a j k μ ≤ a i.castSucc k μ := ih h2 (by simp [i]; omega) μ hμ
      _ ≤ a i.succ k μ := hra i k μ hμ
      _ = a m k μ := by rw [h1]

theorem successor_relation_bound {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : coefficient_level_condition (m + 1) c) (hrc : sign_order_condition_2 p (eq_zero_of_forall_lie_eq_zero c U)) :
    admissible_weight_array (exi_102 (m + 1) c) := by
  intro α γ hαγ k
  rw [relation_row_recovers_coeff hc, relation_row_recovers_coeff hc]
  obtain ⟨μ, hμ, hpos⟩ := exists_positive_recursive_weight hUI ok
  have h := coordinate_profile_mono hrc hαγ k μ hμ
  simp only [eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDensity_3

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeWeight
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.witt_coefficient_submodule_membership ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDensity_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : local_measure_index W (m + 1)} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem interpolation_of_vanishing_lie (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam)
    (hξ : local_index_and_sum_pullback S U lam m ξ) (hc : coefficient_level_condition (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : coefficient_level_condition (m + 1) y)
    (h_loc_23522 : sign_order_condition_2 p (eq_zero_of_forall_lie_eq_zero y U)) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {x : witt_vector_ring p} (hx : IsUnit x) (v : ℤ) :
    matrix_family_bilinear_form (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => Z α ω) v) (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) =
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) := by
  classical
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
    ext i l : 1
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
          hξ.2.pull Z _ 1 _ int_109 h_loc_4062
            (ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det
              (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (scalar_step_matrix r (v : witt_vector_ring p)) (exi_102 (m + 1) y) := by rw [hM]
  have height_linear_forms_le : ∀ s : witt_vector_ring p, ξ Z (scalar_step_matrix r s) (exi_102 (m + 1) y) = ξ Z 1 (exi_102 (m + 1) y) := by
    intro s
    have h := triangular_witt_pullback hξ.2 int_109 (successor_relation_bound hUI ok hy h_loc_23522) (T := scalar_step_matrix r s) (C := 1)
      (fun i j hij => (step_matrix_unitriangular r s).1 hij) (fun i => by rw [(step_matrix_unitriangular r s).2 i]; exact isUnit_one)
      (by rw [Matrix.det_one]; exact isUnit_one)
    rwa [Matrix.mul_one] at h
  rw [h_loc_11017, height_linear_forms_le, ← height_linear_forms_le x]
  exact witt_coordinate_uniformization S hU hUI ok hξ hy hc int_109 x

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeWeight
