module

public import P.TransferInvariantValuationPredicate_M30786
public import P.ExistsSimultaneousValuationWitness_M20111
public import P.ExistsResidueSpecialization_M85227
public import P.Core_M53727

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrixWeights
open DenseRationalPlaceSystem

variable {A : DenseRationalPlaceSystem}

abbrev exists_adjoin_coeffs_of_valuation_cover (a : OrderedFamilyIso A) : OrderedFamilyIso A →₀ ℤ := Finsupp.single a 1

inductive EntropyBoundCertificate (A : DenseRationalPlaceSystem) : (OrderedFamilyIso A →₀ ℤ) → ℝ → Prop
  | neg (t : OrderedFamilyIso A) : EntropyBoundCertificate A (-exists_adjoin_coeffs_of_valuation_cover t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.arithmetic_bounds_of_common_scale) :
      EntropyBoundCertificate A (exists_adjoin_coeffs_of_valuation_cover (exists_multiple_of_eigenvalue_mem U (generated_sublattice_of_mem hU))) (-Real.binEntropy (Fin_101.eta_100 U))
  | add (a b : OrderedFamilyIso A) : EntropyBoundCertificate A (exists_adjoin_coeffs_of_valuation_cover (a + b) - (exists_adjoin_coeffs_of_valuation_cover a + exists_adjoin_coeffs_of_valuation_cover b)) 0
  | sub (a b : OrderedFamilyIso A) : EntropyBoundCertificate A (exists_adjoin_coeffs_of_valuation_cover a + exists_adjoin_coeffs_of_valuation_cover b - exists_adjoin_coeffs_of_valuation_cover (a + b)) 0
  | prime_degree_bounds_map_cast_int_matrix {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : EntropyBoundCertificate A (exists_adjoin_coeffs_of_valuation_cover (exists_multiple_of_eigenvalue_mem (prime_degree_bounds_map_cast_int_matrix g S) (generated_sublattice_map_2 _ h)) - exists_adjoin_coeffs_of_valuation_cover (exists_multiple_of_eigenvalue_mem S h))
        (A.local_component_lifting g S - Fin_101.eta_100 S * Real.log (valued_linear_size g) - integer_matrix_height g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.GeneratedSublattice S) :
      EntropyBoundCertificate A (exists_adjoin_coeffs_of_valuation_cover (exists_multiple_of_eigenvalue_mem (flat S) (generated_sublattice_comap _ h)) + exists_adjoin_coeffs_of_valuation_cover (exists_multiple_of_eigenvalue_mem (height_bound_of_log_estimate S) (generated_sublattice_map_2 _ h)) - exists_adjoin_coeffs_of_valuation_cover (exists_multiple_of_eigenvalue_mem S h))
        (A.local_component_lifting (left_projection_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem action_preserves_arithmetic_bounds (g : configuration_permutation_subgroup prime_measure_index) {U : A.M.Sub Unit} (hU : U ∈ A.arithmetic_bounds_of_common_scale) : (A.act.hom g).app Unit U ∈ A.arithmetic_bounds_of_common_scale := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨x.move g.1, a, hx.move g.2, A.map_step_move g x a hx⟩

def move (g : configuration_permutation_subgroup prime_measure_index) : (OrderedFamilyIso A →₀ ℤ) →+ (OrderedFamilyIso A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem move_coordinate_eq (g : configuration_permutation_subgroup prime_measure_index) (a : OrderedFamilyIso A) : move g (exists_adjoin_coeffs_of_valuation_cover a) = exists_adjoin_coeffs_of_valuation_cover (g • a) := Finsupp.mapDomain_single

theorem EntropyBoundCertificate.move (g : configuration_permutation_subgroup prime_measure_index) {c : OrderedFamilyIso A →₀ ℤ} {γ : ℝ} (h : EntropyBoundCertificate A c γ) : EntropyBoundCertificate A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, move_coordinate_eq] using EntropyBoundCertificate.neg (g • t)
  | step hU => simpa only [move_coordinate_eq, smul_generated_sublattice_element, A.ratio_multiplier_eq] using EntropyBoundCertificate.step (action_preserves_arithmetic_bounds g hU)
  | add a b => simpa only [map_sub, map_add, move_coordinate_eq, OrderedFamilyIso.smul_add_ordered_family] using EntropyBoundCertificate.add (g • a) (g • b)
  | sub a b => simpa only [map_sub, map_add, move_coordinate_eq, OrderedFamilyIso.smul_add_ordered_family] using EntropyBoundCertificate.sub (g • a) (g • b)
  | prime_degree_bounds_map_cast_int_matrix hg h =>
    simpa only [map_sub, move_coordinate_eq, smul_generated_sublattice_element, int_102.Hom.map_polynomial_action, local_lift_equivariant, A.ratio_multiplier_eq] using EntropyBoundCertificate.prime_degree_bounds_map_cast_int_matrix hg (generated_sublattice_act g h)
  | cut h =>
    simpa only [map_sub, map_add, move_coordinate_eq, smul_generated_sublattice_element, int_102.Hom.map_polynomial_action, int_102.Hom.matrix_identity_2, local_lift_equivariant]
      using EntropyBoundCertificate.cut (generated_sublattice_act g h)

def bounded_block_product_decomposition (A : DenseRationalPlaceSystem) : Type 1 := {r : (OrderedFamilyIso A →₀ ℤ) × ℝ // EntropyBoundCertificate A r.1 r.2}

instance : SMul (configuration_permutation_subgroup prime_measure_index) (bounded_block_product_decomposition A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem move_one (c : OrderedFamilyIso A →₀ ℤ) : move 1 c = c := by
  simp only [move, one_smul]
  exact Finsupp.mapDomain_id

theorem move_mul (g h : configuration_permutation_subgroup prime_measure_index) (c : OrderedFamilyIso A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, mul_smul]
  exact Finsupp.mapDomain_comp (f := (h • ·)) (g := (g • ·))

instance : MulAction (configuration_permutation_subgroup prime_measure_index) (bounded_block_product_decomposition A) where
  one_smul _ := Subtype.ext (Prod.ext (move_one _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def toGradedFractionGenerators : (OrderedFamilyIso A →₀ ℤ) →+ GradedFractionGenerators A := (Finsupp.linearCombination ℤ transfer_invariant_valuation_predicate).toAddMonoidHom

theorem coordinate_transfer_eq (a : OrderedFamilyIso A) : toGradedFractionGenerators (exists_adjoin_coeffs_of_valuation_cover a) = transfer_invariant_valuation_predicate a := (Finsupp.linearCombination_single ℤ 1 a).trans (one_smul _ _)

theorem EntropyBoundCertificate.graded_bound_of_entropy {c : OrderedFamilyIso A →₀ ℤ} {γ : ℝ} (h : EntropyBoundCertificate A c γ) : graded_fraction_bound (toGradedFractionGenerators c) γ := by
  cases h with
  | neg t => simpa only [map_neg, coordinate_transfer_eq] using graded_fraction_bound.exi_106 t
  | step hU => simpa only [coordinate_transfer_eq] using graded_fraction_bound.scaled_box_comparison (.con_101 hU)
  | add a b => simpa only [map_sub, map_add, coordinate_transfer_eq, sub_self] using graded_fraction_bound.exists_bounded_local_ideal_expansion
  | sub a b => simpa only [map_sub, map_add, coordinate_transfer_eq, sub_self] using graded_fraction_bound.exists_bounded_local_ideal_expansion
  | prime_degree_bounds_map_cast_int_matrix hg h => simpa only [map_sub, coordinate_transfer_eq] using graded_fraction_bound.frobenius_descent_of_stable (.prime_degree_bounds_map_cast_int_matrix hg h)
  | cut h => simpa only [map_sub, map_add, coordinate_transfer_eq] using graded_fraction_bound.frobenius_descent_of_stable (.mat_100 h)

def exists_sum_mul_of_mem_gen (r : bounded_block_product_decomposition A) : OrderedFamilyIso A →₀ ℤ := r.1.1

theorem weierstrass_operator_add (n n' : bounded_block_product_decomposition A →₀ ℕ) : FiniteSupportGroup.exists_simultaneous_valuation_witness exists_sum_mul_of_mem_gen (n + n') = FiniteSupportGroup.exists_simultaneous_valuation_witness exists_sum_mul_of_mem_gen n + FiniteSupportGroup.exists_simultaneous_valuation_witness exists_sum_mul_of_mem_gen n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem eval_single_eq_coordinate (r : bounded_block_product_decomposition A) (k : ℕ) : FiniteSupportGroup.exists_simultaneous_valuation_witness exists_sum_mul_of_mem_gen (Finsupp.single r k) = k • exists_sum_mul_of_mem_gen r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem graded_bound_of_weighted_sum (n : bounded_block_product_decomposition A →₀ ℕ) : graded_fraction_bound (toGradedFractionGenerators (FiniteSupportGroup.exists_simultaneous_valuation_witness exists_sum_mul_of_mem_gen n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [FiniteSupportGroup.exists_simultaneous_valuation_witness] using graded_fraction_bound.exists_bounded_local_ideal_expansion
  | add n n' h h' =>
    rw [weierstrass_operator_add, map_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    exact h.add h'
  | single r k =>
    rw [eval_single_eq_coordinate, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.graded_bound_of_entropy.local_data_add_nsmul k

def coefficient_balance (c : OrderedFamilyIso A →₀ ℤ) : Prop := ∃ n, FiniteSupportGroup.exists_simultaneous_valuation_witness exists_sum_mul_of_mem_gen n = c

theorem EntropyBoundCertificate.balance_of_entropy_bound {c : OrderedFamilyIso A →₀ ℤ} {γ : ℝ} (h : EntropyBoundCertificate A c γ) : coefficient_balance c :=
  ⟨Finsupp.single ⟨(c, γ), h⟩ 1, (eval_single_eq_coordinate _ _).trans (one_smul _ _)⟩

theorem coefficient_balance.add {c c' : OrderedFamilyIso A →₀ ℤ} (h : coefficient_balance c) (h' : coefficient_balance c') : coefficient_balance (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', weierstrass_operator_add n n'⟩

theorem coordinate_dichotomy_condition (a : OrderedFamilyIso A) : coefficient_balance (exists_adjoin_coeffs_of_valuation_cover a) := by
  induction a using OrderedFamilyIso.algebraic_independent_of_adjoin_eq_top with | _ ι S h
  refine generated_sublattice_induction_1 (P := fun ι _ S => ∀ h : A.GeneratedSublattice S, coefficient_balance (exists_adjoin_coeffs_of_valuation_cover (exists_multiple_of_eigenvalue_mem S h))) ?_ ?_ ?_ ?_ ?_ h h
  · exact fun U hU _ => (EntropyBoundCertificate.step hU).balance_of_entropy_bound
  · intro ι κ _ _ S S' h h' ih ih' _
    have := (EntropyBoundCertificate.add (exists_multiple_of_eigenvalue_mem S h) (exists_multiple_of_eigenvalue_mem S' h')).balance_of_entropy_bound.add ((ih h).add (ih' h'))
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ e S h ih _
    rw [eigenvalue_mem_reindex e h]
    exact ih h
  · intro ι κ _ _ g S h hg ih _
    have := (EntropyBoundCertificate.prime_degree_bounds_map_cast_int_matrix hg h).balance_of_entropy_bound.add (ih h)
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ S h ih
    have := (EntropyBoundCertificate.cut h).balance_of_entropy_bound.add (ih h)
    rw [sub_add_cancel] at this
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have h₁ := this.add (EntropyBoundCertificate.neg (exists_multiple_of_eigenvalue_mem (height_bound_of_log_estimate S) (generated_sublattice_map_2 _ h))).balance_of_entropy_bound
      rwa [add_neg_cancel_right] at h₁
    · have h₁ := this.add (EntropyBoundCertificate.neg (exists_multiple_of_eigenvalue_mem (flat S) (generated_sublattice_comap _ h))).balance_of_entropy_bound
      rwa [add_neg_cancel_comm] at h₁

theorem exists_separating_vector_over_base (A : DenseRationalPlaceSystem) : ∃ f : OrderedFamilyIso A → ℝ, (∀ (g : configuration_permutation_subgroup prime_measure_index) a, f (g • a) = f a) ∧
    ∃ φ : (OrderedFamilyIso A →₀ ℤ) →+ ℝ, (∀ a, φ (exists_adjoin_coeffs_of_valuation_cover a) = f a) ∧ ∀ c γ, EntropyBoundCertificate A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hg⟩ := FiniteSupportGroup.locally_finite_action_bound (G := configuration_permutation_subgroup prime_measure_index) configuration_permutation_subgroup.reduced_algebra_integrality
    (exists_sum_mul_of_mem_gen (A := A)) (fun r => r.1.2)
    (fun g r b => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => graded_fraction_bound.nonpos_of_zero_fraction_bound (A := A) (by simpa only [hn, map_zero] using graded_bound_of_weighted_sum n))
    coordinate_dichotomy_condition (fun b => (EntropyBoundCertificate.neg b).balance_of_entropy_bound)
  refine ⟨f, hg, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, fun c γ h => ?_⟩
  simpa [Finsupp.linearCombination_apply, exists_sum_mul_of_mem_gen] using hf ⟨(c, γ), h⟩

end Ari_102.FiniteMatrixWeights
