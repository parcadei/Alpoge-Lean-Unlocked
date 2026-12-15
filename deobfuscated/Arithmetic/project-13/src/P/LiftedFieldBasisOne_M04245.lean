import P.CoordinatePairWeight_M63128
import P.WeightedProductBound_M11445
import P.LiftedBasisMatrixAction_M93689
import P.IndependentSumMatrixEstimate_M60458

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis

namespace w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.PrimeIdeal_1

section invariant_form_matrix
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n}
  {ξ : local_measure_index W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → characteristic_locus → ZMod (p ^ n)) (α γ : A) (j : Fin n)

def prime_power_residue_coordinate : Unit × Bool → characteristic_locus → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α

variable {Z α γ j}

omit [Fact p.Prime] in
theorem uniformization_of_distinct_indices (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (h : α ≠ γ) :
    siegel_uniformization_1 (fun ω x => prime_power_residue_coordinate Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert int_109.comp (prime_condition_of_surjective f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, prime_power_residue_coordinate]

omit [NeZero p] in
theorem lifted_basis_row_operation (h : α ≠ γ) (z : witt_vector_ring p) :
    IntegralDifferentialBasis (witt_row_operation α γ z (1 : Matrix A A (witt_vector_ring p))) := by
  have e : (fun a l => ((witt_row_operation α γ z (1 : Matrix A A (witt_vector_ring p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [witt_row_operation, paired_row_transform, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold IntegralDifferentialBasis
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero
      (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

def prime_coordinate_weight (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 :=
  fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

omit [NeZero p] in
theorem lifted_field_basis_one : IntegralDifferentialBasis (1 : Matrix A A (witt_vector_ring p)) := by
  have e : (fun a l => ((1 : Matrix A A (witt_vector_ring p)) a l).coeff 0) = (1 : Matrix A A (padic_matrix_set_transform p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold IntegralDifferentialBasis
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)

omit [NeZero p] in
theorem lifted_field_basis_witt_row (z : witt_vector_ring p) : IntegralDifferentialBasis (witt_coordinate_row () z) := by
  unfold IntegralDifferentialBasis
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [witt_coordinate_row] at this

omit [Fintype A] in
theorem pair_weight_eq_single_add : coordinate_pair_weight α γ j = Pi.single (α, j) 1 + prime_coordinate_weight γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [coordinate_pair_weight, prime_coordinate_weight, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]

theorem coordinate_row_add_weight (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : witt_vector_ring p) :
    ξ Z (witt_row_operation α γ z 1) (coordinate_pair_weight α γ j) =
      ξ (prime_power_residue_coordinate Z α γ) (witt_coordinate_row () z) (Pi.single ((), j) 1) ⊞₂ ξ Z 1 (prime_coordinate_weight γ j) := by
  have hw := lifted_basis_row_operation h z
  rw [pair_weight_eq_single_add, fr.add _ _ _ _ int_109 hw]
  let h_loc_10923 : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let h_loc_13076 : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have h_loc_3327 : ∀ u, h_loc_10923 u = α := fun _ => rfl
  have h_loc_20435 : ∀ u, h_loc_13076 u = γ := fun _ => rfl
  have s1 := fr.sub Z (witt_row_operation α γ z 1) h_loc_10923 (Pi.single (α, j) 1) int_109 hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (witt_row_operation α γ z 1) h_loc_13076 (prime_coordinate_weight γ j) int_109 hw fun q hq => by
    simp only [prime_coordinate_weight]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have mul_vec_eq_zero_of_det_ne_zero := fr.sub Z 1 h_loc_13076 (prime_coordinate_weight γ j) int_109 lifted_field_basis_one fun q hq => by
    simp only [prime_coordinate_weight]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : prime_power_residue_coordinate Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, prime_power_residue_coordinate]
  have pl := fr.pull Z L (witt_coordinate_row () z) (Pi.single ((), j) 1) int_109 (by
    convert uniformization_of_distinct_indices int_109 h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (lifted_field_basis_witt_row z)
  rw [← hL] at pl
  rw [s1, s2, mul_vec_eq_zero_of_det_ne_zero, pl]
  congr 1
  · congr 1
    · funext u l
      simp [h_loc_3327, witt_row_operation, paired_row_transform, witt_coordinate_row, Matrix.mul_apply, L, Fintype.sum_prod_type,
          Matrix.one_apply,
        Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [h_loc_3327, Pi.single_apply]
  · congr 1
    funext u l
    simp [h_loc_20435, witt_row_operation, paired_row_transform, Matrix.one_apply, h]

omit [Fintype A] in
theorem coordinate_pair_norm_bound (h : α ≠ γ) (m : ℕ) :
    number_field_zeta_condition.norm_kronecker_eq_mul (fun i => coordinate_pair_weight α γ j (α, i)) (m + 1) ≤
        number_field_zeta_condition.norm_kronecker_eq_mul (fun i => coordinate_pair_weight α γ j (γ, i)) m := by
  have hα : ∀ i, coordinate_pair_weight α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [coordinate_pair_weight, h]
  have hγ : ∀ i, coordinate_pair_weight α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [coordinate_pair_weight, Ne.symm h]
  unfold number_field_zeta_condition.norm_kronecker_eq_mul
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte,
                                                                            le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]

theorem teichmuller_row_operation_weight (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : witt_vector_ring p) :
    ξ Z (witt_row_operation α γ z 1) (coordinate_pair_weight α γ j) =
      ξ Z (witt_row_operation α γ (WittVector.teichmuller p (z.coeff 0)) 1) (coordinate_pair_weight α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have exists_det_difference_representation : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := padic_matrix_set_transform p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at exists_det_difference_representation
  obtain ⟨χ, hχ⟩ := exists_det_difference_representation
  have e : witt_row_operation α γ z (1 : Matrix A A (witt_vector_ring p)) =
      (witt_row_operation α γ t (1 : Matrix A A (witt_vector_ring p))).updateRow α
      (witt_row_operation α γ t (1 : Matrix A A (witt_vector_ring p)) α +
          ((p : witt_vector_ring p) ^ 1 * χ) • witt_row_operation α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [witt_row_operation, paired_row_transform, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : witt_vector_ring p) * χ := by linear_combination (-1 : witt_vector_ring p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [witt_row_operation, paired_row_transform, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.finite_polynomial_system_estimate Z _ _ α γ 1 χ h int_109 (lifted_basis_row_operation h t) (coordinate_pair_norm_bound h)]

theorem single_coordinate_reindex (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : siegel_uniformization_1 (fun ω (_ : Unit) => Z a ω) :=
    int_109.comp (prime_condition_of_surjective (AddMonoidHom.pi fun _ : Unit =>
        Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have exists_subst_hom_preserving_constant := fr.sub Z 1 ia (Pi.single (a, i) 1) int_109 lifted_field_basis_one fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) int_109 (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) lifted_field_basis_one
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, exists_subst_hom_preserving_constant]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]

def prime_coordinate_pair_weight (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := coordinate_pair_weight γ α j

omit [Fintype A] in
theorem prime_weight_zero_1 (a : A) (hj : (j : ℕ) = 0) : prime_coordinate_weight a j = 0 := by
  funext x
  simp [prime_coordinate_weight, hj]

omit [Fintype A] in
theorem prime_weight_succ (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    prime_coordinate_weight a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [prime_coordinate_weight, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega

theorem functional_zero_weights (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) :
    ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) int_109 lifted_field_basis_one
  rwa [zero_smul, MetricCone.nnreal_zero_smul] at this

def weight_pair_functional (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * sum_100 A n κ x y * b y

theorem weight_pair_add_left (a a' c : A × Fin n → ℝ≥0) : weight_pair_functional κ (a + a') c =
    weight_pair_functional κ a c + weight_pair_functional κ a' c := by
  simp only [weight_pair_functional, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem weight_pair_add_right (a c c' : A × Fin n → ℝ≥0) : weight_pair_functional κ a (c + c') =
    weight_pair_functional κ a c + weight_pair_functional κ a c' := by
  simp only [weight_pair_functional, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem weight_pair_zero_left (c : A × Fin n → ℝ≥0) : weight_pair_functional κ 0 c = 0 := by simp [weight_pair_functional]

theorem weight_pair_zero_right (a : A × Fin n → ℝ≥0) : weight_pair_functional κ a 0 = 0 := by simp [weight_pair_functional]

theorem pair_functional_single_single (x y : A × Fin n) : weight_pair_functional κ (Pi.single x 1) (Pi.single y 1) =
    sum_100 A n κ x y := by
  simp only [weight_pair_functional, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem coordinate_bilinear_identity (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (h : α ≠ γ) :
    matrix_family_bilinear_form (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (coordinate_pair_weight α γ j)) = ((j : ℕ) + 1) * κ ∧
    matrix_family_bilinear_form (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (prime_coordinate_pair_weight α γ j)) = (j : ℕ) * κ ∧
    isi_100 (ξ Z 1 (coordinate_pair_weight α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← pairing_self_eq_norm_sq, fr.gram _ _ _ _ int_109 lifted_field_basis_one, fr.gram _ _ _ _ int_109 lifted_field_basis_one,
      fr.gram _ _ _ _ int_109 lifted_field_basis_one]
  change weight_pair_functional κ _ _ = _ ∧ weight_pair_functional κ _ _ = _ ∧ weight_pair_functional κ _ _ = _
  rw [prime_coordinate_pair_weight, pair_weight_eq_single_add, pair_weight_eq_single_add]
  simp only [weight_pair_add_left, weight_pair_add_right, pair_functional_single_single]
  by_cases hj : (j : ℕ) = 0
  · simp only [prime_weight_zero_1 _ hj, weight_pair_zero_left, weight_pair_zero_right, sum_100, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [prime_weight_succ _ hk, pair_functional_single_single, sum_100, hk]
    simp [h, Ne.symm h]
    ring

def witt_pair_matrix (α γ : A) : Matrix Bool A (witt_vector_ring p) :=
  fun b l => (1 : Matrix A A (witt_vector_ring p)) (if b then γ else α) l

def bool_embedding (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩

omit [Fintype A] [DecidableEq A] in
theorem binary_selector_apply (h : α ≠ γ) (b : Bool) : bool_embedding h b = if b then γ else α := rfl

omit [NeZero p] [Fintype A] in
theorem row_operation_submatrix (h : α ≠ γ) (z : witt_vector_ring p) :
    witt_row_transform z (witt_pair_matrix α γ) = (witt_row_operation α γ z (1 : Matrix A A (witt_vector_ring p))).submatrix
        (bool_embedding h) id := by
  funext b l
  cases b <;> simp [witt_row_transform, witt_row_operation, paired_row_transform, witt_pair_matrix, binary_selector_apply, Matrix.one_apply, h]

omit [NeZero p] in
theorem row_transform_preserves_basis (h : α ≠ γ) (z : witt_vector_ring p) : IntegralDifferentialBasis (witt_row_transform z (witt_pair_matrix α γ)) := by
  rw [row_operation_submatrix h]
  exact (lifted_basis_row_operation h z).comp _ (bool_embedding h).injective

theorem row_transform_pair_weight (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : witt_vector_ring p) :
    ξ Z (witt_row_operation α γ z 1) (coordinate_pair_weight α γ j) =
        ξ Z (witt_row_transform z (witt_pair_matrix α γ)) (signed_coordinate_weight_1 j) := by
  rw [fr.sub Z _ (bool_embedding h) _ int_109 (lifted_basis_row_operation h z) fun q hq => ?_, row_operation_submatrix h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [coordinate_pair_weight, signed_coordinate_weight_1, binary_selector_apply, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [binary_selector_apply, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [binary_selector_apply, e]⟩
    simp [coordinate_pair_weight, hα, hγ]

theorem row_operation_pairing (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (h : α ≠ γ) {a b : padic_matrix_set_transform p}
    (hab : a ≠ b) :
    matrix_family_bilinear_form (ξ Z (witt_row_operation α γ (WittVector.teichmuller p a) 1) (coordinate_pair_weight α γ j))
      (ξ Z (witt_row_operation α γ (WittVector.teichmuller p b) 1) (coordinate_pair_weight α γ j)) =
          2 * (j : ℕ) * κ := by
  rw [row_transform_pair_weight fr int_109 h, row_transform_pair_weight fr int_109 h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : IntegralDifferentialBasis (witt_pair_matrix α γ : Matrix Bool A (witt_vector_ring p)) :=
      lifted_field_basis_one.comp _ (bool_embedding h).injective
  have P := binary_sum_of_unit_difference_1 p W n ζ ξ κ fr Z (witt_pair_matrix α γ) j ta tb ta int_109 hw hu
  obtain ⟨G₁, G₂, -⟩ := prime_residue_bound_holds p W n ζ ξ κ fr Z (witt_row_transform ta (witt_pair_matrix α γ)) j int_109
      (row_transform_preserves_basis h ta)
  have box := ContinuousWeights.pairing_add_self (ξ Z (witt_row_transform ta (witt_pair_matrix α γ)) (signed_coordinate_weight_1 j))
    (ξ Z (witt_row_transform tb (witt_pair_matrix α γ)) (signed_coordinate_weight_1 j))
  rw [P, G₂, G₁] at box
  linarith

omit [Fintype A] in
theorem coordinate_pair_weight_sum (h : α ≠ γ) :
    paired_integrals_eq_diagonal n κ (fun i => coordinate_pair_weight α γ j (α, i)) - paired_integrals_eq_diagonal n κ
        (fun i => coordinate_pair_weight α γ j (γ, i)) = κ := by
  have hα : ∀ i, coordinate_pair_weight α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [coordinate_pair_weight, h]
  have hγ : ∀ i, coordinate_pair_weight α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [coordinate_pair_weight, Ne.symm h]
  simp only [number_field_zeta_condition.paired_integrals_eq_diagonal, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have eva_108 : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [eva_108]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring

variable (b : ResidueMeasureFamily ζ κ (fun _ : Unit => (j : ℕ)) (prime_power_residue_coordinate Z α γ))

theorem lie_equation_coordinate_weight (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) (side : Bool) :
    induced_element_map (b.eta_100 ()) ((b.X ()).ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ ((j : ℕ) + 1))) • lie_preservation_equations side.toNat))) =
      ξ Z 1 (prime_coordinate_weight (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, _root_.zero_smul, show map_aeval_eq_zero_of_ker_le (0 : weighted_polynomial_submodule_of_lattice_pairs p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).exists_bihomogeneous_coordinates.bot, prime_weight_zero_1 _ hj,
      functional_zero_weights fr int_109]
    exact Fin_101.cone_map_zero _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have analytic_bound_of_normalizer_reduction : k < n := by omega
    have hln : ∀ a : weighted_polynomial_submodule_of_lattice_pairs p (j : ℕ), map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) =
        homogeneous_gluing_base_change a ((⟨k, analytic_bound_of_normalizer_reduction⟩ : Fin n) + 1) := by
      intro a
      simp only [Pri_101.homogeneous_gluing_base_change, map_aeval_eq_zero_of_ker_le]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, prime_weight_succ _ hk]
    cases side
    · have e := b.residue_index_condition () 0 ⟨k, analytic_bound_of_normalizer_reduction⟩ (by simp; omega)
      simp only [dist_le_of_rare_residue_error, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
      refine e.trans ?_
      exact single_coordinate_reindex fr int_109 α _
    · have e := b.rational_field_element () ⟨k, analytic_bound_of_normalizer_reduction⟩ (by simp; omega)
      refine e.trans ?_
      exact single_coordinate_reindex fr int_109 γ _

theorem prime_coordinate_weight_formula (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) :
    induced_element_map (b.eta_100 ()) ((b.X ()).ζ (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ ((j : ℕ) + 1))) • lie_preservation_equations 1))) =
        ξ Z 1 (prime_coordinate_weight γ j) :=
  lie_equation_coordinate_weight b fr int_109 true

theorem pullback_single_eq (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) :
    induced_element_map (b.eta_100 ()) ((b.X ()).ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.residue_index_condition () 0 j le_rfl
  simp only [dist_le_of_rare_residue_error, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
  have hln : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p (j : ℕ)) = Pri_101.homogeneous_gluing_base_change (lie_preservation_equations 0) ((j : ℕ) + 1) := by
    simp [Pri_101.homogeneous_gluing_base_change, map_aeval_eq_zero_of_ker_le]
  rw [hln]
  exact e.trans (single_coordinate_reindex fr int_109 α j)

theorem paired_coordinate_formula (fr : SumPullbackCompatibility ζ ξ κ) (int_109 : siegel_uniformization_1 (fun ω α => Z α ω)) :
    induced_element_map (b.eta_100 ()) ((b.X ()).ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1)) ⊞₂ (b.X ()).ζ
        (map_aeval_eq_zero_of_ker_le ((p : ZMod (p ^ ((j : ℕ) + 1))) • lie_preservation_equations 0))) =
      ξ Z 1 (prime_coordinate_pair_weight α γ j) := by
  rw [induced_element_map, Fin_101.map_binary_sum]
  have e := b.rational_field_element () j le_rfl
  have hln : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p (j : ℕ)) = Pri_101.homogeneous_gluing_base_change (lie_preservation_equations 1) ((j : ℕ) + 1) := by
    simp [Pri_101.homogeneous_gluing_base_change, map_aeval_eq_zero_of_ker_le]
  rw [hln, e, show ζ (fun _ : Unit => prime_power_residue_coordinate Z α γ ((), true)) (Pi.single ((), j) 1) =
      ξ Z 1 (Pi.single (γ, j) 1)
    from single_coordinate_reindex fr int_109 γ j]
  have low := lie_equation_coordinate_weight b fr int_109 false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [induced_element_map] at low
  rw [low, prime_coordinate_pair_weight, pair_weight_eq_single_add, fr.add _ _ _ _ int_109 lifted_field_basis_one]
end invariant_form_matrix
end w_arith.AllDegreesForm_1.ExactFibreBounds.FixedPairDecomposition.PrimeIdeal_1
