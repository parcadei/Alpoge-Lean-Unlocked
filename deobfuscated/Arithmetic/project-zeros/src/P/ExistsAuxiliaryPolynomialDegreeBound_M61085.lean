module

public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948
public import P.DistLeOfObservableFamilyClose_M80661
public import P.ExistsFlatMeasureOfEvenPrimePower_M62868
public import P.ConstantRadiusFamilyEstimate_M39815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeBlockWeights
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3

section Blocks
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {ζ : Ari_102.number_field_zeta_condition.IndependentSum W n} {ξ : local_measure_index W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

def sq_box_card_le_pow (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun α => a (α, q.2)) (fun _ => 0) q.1

def exists_auxiliary_polynomial_degree_bound (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun _ => 0) (fun α => a (α, q.2)) q.1

def wt (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun α => a (α, q.2)) (fun α => a (α, q.2)) q.1

theorem weight_parts_add_eq_weight (a : ι × Fin n → ℝ≥0) : sq_box_card_le_pow a + exists_auxiliary_polynomial_degree_bound a = wt a := by
  funext ⟨i, j⟩
  cases i <;> simp [sq_box_card_le_pow, exists_auxiliary_polynomial_degree_bound, wt]

def witt_block_matrix_1 (w : Matrix ι ι (witt_vector_ring p)) (s : Finset ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) (witt_vector_ring p) :=
  Matrix.fromBlocks w (Matrix.of fun α β => if α ∈ s then w α β else 0) 0 w

theorem principal_block_lifted_basis_of_unit_det {w : Matrix ι ι (witt_vector_ring p)} (hw : IsUnit w.det) (s : Finset ι) : IntegralDifferentialBasis (witt_block_matrix_1 w s) :=
  ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det
    (by rw [witt_block_matrix_1, Matrix.det_fromBlocks_zero₂₁]; exact hw.mul hw)

theorem sum_matrix_right_apply (w : Matrix ι ι (witt_vector_ring p)) {s : Finset ι} {α : ι} (hα : α ∉ s) :
    witt_block_matrix_1 w (insert α s) = (witt_block_matrix_1 w s).updateRow (Sum.inl α)
      (witt_block_matrix_1 w s (Sum.inl α) + ((p : witt_vector_ring p) ^ 0 * 1) • witt_block_matrix_1 w s (Sum.inr α)) := by
  ext (i | i) (j | j) <;>
    simp only [witt_block_matrix_1, Matrix.updateRow_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Finset.mem_insert, Matrix.zero_apply, Sum.inl.injEq, reduceCtorEq, if_false, pow_zero,
      one_mul, mul_zero, add_zero, zero_add] <;>
    split_ifs <;> simp_all

theorem xi_sum_matrix_eq (hξ : SumPullbackCompatibility ζ ξ κ) {w : Matrix ι ι (witt_vector_ring p)} (hw : IsUnit w.det)
    (Z : ι ⊕ ι → characteristic_locus → ZMod (p ^ n)) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (a : ι × Fin n → ℝ≥0) (s : Finset ι) :
    ξ Z (witt_block_matrix_1 w s) (wt a) = ξ Z (witt_block_matrix_1 w ∅) (wt a) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert α₀ s₀ hα ih =>
    rw [sum_matrix_right_apply w hα, hξ.finite_polynomial_system_estimate Z (witt_block_matrix_1 w s₀) (wt a) (Sum.inl α₀) (Sum.inr α₀) 0 1 Sum.inl_ne_inr int_109
      (principal_block_lifted_basis_of_unit_det hw s₀) (fun k => le_of_eq rfl), ih]

theorem integer_submatrix_factorization (hξ : SumPullbackCompatibility ζ ξ κ) {w : Matrix ι ι (witt_vector_ring p)} (hw : IsUnit w.det)
    {M : Matrix (ι ⊕ ι) (ι ⊕ ι) (witt_vector_ring p)} (hM : IntegralDifferentialBasis M) (e : ι ↪ ι ⊕ ι) (L : Matrix ι (ι ⊕ ι) ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → witt_vector_ring p))
    (Z : ι ⊕ ι → characteristic_locus → ZMod (p ^ n)) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (Y : ι → characteristic_locus → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (h_mem_1021 : siegel_uniformization_1 fun ω α => Y α ω)
    (b : (ι ⊕ ι) × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (analytic_polynomial_condition_of_special_linear : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have hw' : IntegralDifferentialBasis w := ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det hw
  have h_mem_505 : siegel_uniformization_1 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact h_mem_1021
  have positive_matrix_family_data := hξ.pull Z L w a int_109 h_mem_505 hw'
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at positive_matrix_family_data
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b int_109 hM analytic_polynomial_condition_of_special_linear, hML, hb, positive_matrix_family_data]

theorem xi_sum_pullback_compatibility (hξ : SumPullbackCompatibility ζ ξ κ) {w : Matrix ι ι (witt_vector_ring p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Le (fun E : characteristic_locus → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a)
      (fun E : characteristic_locus → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := by
  intro E E' h_loc_108
  show ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a =
    ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
  set Z : ι ⊕ ι → characteristic_locus → ZMod (p ^ n) := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α) with h_arg_7554
  have int_109 : siegel_uniformization_1 fun ω α => Z α ω := by
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_108 (Equiv.sumArrowEquivProdArrow ι ι (ZMod (p ^ n))).symm
    convert h using 1
    funext ω β
    cases β <;> rfl
  have hE : siegel_uniformization_1 fun ω α => E ω α := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_108
  have hle_121 : siegel_uniformization_1 fun ω α => E' ω α := FiniteMeasureModels.uniformization_right h_loc_108
  have hS : siegel_uniformization_1 fun ω α => E ω α + E' ω α := by
    have h := siegel_uniformization_1.comp h_loc_108 (prime_condition_of_surjective (AddMonoidHom.fst (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n)) +
      AddMonoidHom.snd (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n))) fun y => ⟨(y, 0), by simp⟩)
    convert h using 1
    funext ω α
    simp
  have hlo_200 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ ι) → sq_box_card_le_pow a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · exact absurd ⟨i, rfl⟩ h
    · rfl
  have hr0 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inr, Sum.inr_injective⟩ : ι ↪ ι ⊕ ι) → exists_auxiliary_polynomial_degree_bound a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · rfl
    · exact absurd ⟨i, rfl⟩ h
  have h1 : ξ Z (witt_block_matrix_1 w Finset.univ) (sq_box_card_le_pow a) = ξ (fun α ω => E ω α + E' ω α) w a :=
    integer_submatrix_factorization hξ hw (principal_block_lifted_basis_of_unit_det hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 1)
      (by ext α (β | β) <;> simp [witt_block_matrix_1, Matrix.mul_apply, Matrix.one_apply])
      Z int_109 _ (fun α ω => by simp [Fintype.sum_sum_type, h_arg_7554, Matrix.one_apply]) hS (sq_box_card_le_pow a) a hlo_200 fun q => rfl
  have h2 : ξ Z (witt_block_matrix_1 w Finset.univ) (exists_auxiliary_polynomial_degree_bound a) = ξ (fun α ω => E' ω α) w a :=
    integer_submatrix_factorization hξ hw (principal_block_lifted_basis_of_unit_det hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [witt_block_matrix_1, Matrix.mul_apply, Matrix.one_apply])
      Z int_109 _ (fun α ω => by simp [Fintype.sum_sum_type, h_arg_7554, Matrix.one_apply]) hle_121 (exists_auxiliary_polynomial_degree_bound a) a hr0 fun q => rfl
  have h3 : ξ Z (witt_block_matrix_1 w ∅) (sq_box_card_le_pow a) = ξ (fun α ω => E ω α) w a :=
    integer_submatrix_factorization hξ hw (principal_block_lifted_basis_of_unit_det hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 0)
      (by ext α (β | β) <;> simp [witt_block_matrix_1, Matrix.mul_apply, Matrix.one_apply])
      Z int_109 _ (fun α ω => by simp [Fintype.sum_sum_type, h_arg_7554, Matrix.one_apply]) hE (sq_box_card_le_pow a) a hlo_200 fun q => rfl
  have h4 : ξ Z (witt_block_matrix_1 w ∅) (exists_auxiliary_polynomial_degree_bound a) = ξ (fun α ω => E' ω α) w a :=
    integer_submatrix_factorization hξ hw (principal_block_lifted_basis_of_unit_det hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [witt_block_matrix_1, Matrix.mul_apply, Matrix.one_apply])
      Z int_109 _ (fun α ω => by simp [Fintype.sum_sum_type, h_arg_7554, Matrix.one_apply]) hle_121 (exists_auxiliary_polynomial_degree_bound a) a hr0 fun q => rfl
  calc ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
      = ξ Z (witt_block_matrix_1 w Finset.univ) (sq_box_card_le_pow a) ⊞₂ ξ Z (witt_block_matrix_1 w Finset.univ) (exists_auxiliary_polynomial_degree_bound a) := by rw [h1, h2]
    _ = ξ Z (witt_block_matrix_1 w Finset.univ) (wt a) := by
      rw [← hξ.add Z _ _ _ int_109 (principal_block_lifted_basis_of_unit_det hw _), weight_parts_add_eq_weight]
    _ = ξ Z (witt_block_matrix_1 w ∅) (wt a) := xi_sum_matrix_eq hξ hw Z int_109 a _
    _ = ξ Z (witt_block_matrix_1 w ∅) (sq_box_card_le_pow a) ⊞₂ ξ Z (witt_block_matrix_1 w ∅) (exists_auxiliary_polynomial_degree_bound a) := by
      rw [← weight_parts_add_eq_weight, hξ.add Z _ _ _ int_109 (principal_block_lifted_basis_of_unit_det hw _)]
    _ = ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a := by rw [h3, h4]

theorem xi_unimodular_pullback (hξ : SumPullbackCompatibility ζ ξ κ) {w : Matrix ι ι (witt_vector_ring p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Eqv (fun E : characteristic_locus → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := fun g E hE =>
  hξ.modular_action_equivariance (fun α ω => E ω α) w a g hE
    (ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det hw)

end Blocks

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : local_measure_index W (m + 1)} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem residue_assignment_transpose (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (x : witt_vector_ring p) :
    EquivariantFiltrationAssignment (fun E : characteristic_locus → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (scalar_step_matrix r x) (exi_102 (m + 1) c)) ∧
      Le (fun E : characteristic_locus → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (scalar_step_matrix r x) (exi_102 (m + 1) c))
        (fun E : characteristic_locus → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (scalar_step_matrix r x) (exi_102 (m + 1) c)) := by
  have hw : IsUnit (scalar_step_matrix (R := witt_vector_ring p) r x).det := by rw [det_elementary_matrix_1]; exact isUnit_one
  exact ⟨⟨xi_unimodular_pullback hξ.2 hw _, fun E hE => PrimeSumMeasure.xi_mem_polar_cone hξ.2 hw _ hE⟩, xi_sum_pullback_compatibility hξ.2 hw _⟩

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeBlockWeights
