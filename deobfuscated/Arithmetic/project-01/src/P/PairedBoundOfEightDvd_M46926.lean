import P.PadicAutomorphismConditionPow_M15612
import P.EmbeddingSubstitutionIdentity_M01202

namespace NumberFieldEmbeddings_1

open Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData int_106 is_dependent_over_set.MonomialExpansion Polynomial finite_place_sum finite_place_sum.K finite_place_sum.K.BoundedCentralizerWitness

theorem paired_bound_of_eight_dvd {L : Equ_100} [NumberField L] {e E g} (X : Ab L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : Alg_100 →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (h_arg_11392 : 8 ∣ r) (u : PairedRepresentationBounds ε fun b : FiniteRelationWitnesses (Fin g) r => X.θ (exists_coordinate_slice_degree_lt_three b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : auxiliary_index_type (Fin g) → F), ThetaAdditionLaw E' θ' ∧
      coefficient_order_condition 2 θ' ∧ coefficient_degree_condition E' ∧ ∀ τ q, q ≠ 0 → padic_automorphism_condition ε q τ.1 → group_condition_of_coprime X.Φ τ 32 → ∀ a a' : auxiliary_index_type (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, exists_homogeneous_polynomial_over_algebra 4 E' θ' a b ^ q = c * exists_homogeneous_polynomial_over_algebra 4 E' θ' a' b := by
  have h := period_matrix_intertwining_2 X.dyadic_quadratic_valuation_bound
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := IntegralPolynomials_4.exists_alg_closed_valuation_extension ε
  obtain ⟨m, ϑ, m0, hθ, exists_integral_regular_representation⟩ := exists_nonvanishing_relation_witness hR hρ t h h_arg_11392 r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (theta_character_norm_eq_one h s).le⟩
  have k := theta_addition_of_rescaling ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := two_ne_zero_2 (F := F) t
  have s := k.map_aeval_eq_zero_of_ker_le t' h_arg_11392 r₀ exists_integral_regular_representation
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : ThetaAdditionLaw (fun s => ε (E s)) fun a => ε (ϑ a) := theta_addition_of_rescaling (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : FiniteRelationWitnesses (Fin g) 4, ε (ϑ (a + exists_coordinate_slice_degree_lt_three b)) ≠ 0 := by
    obtain ⟨b, o⟩ := Function.ne_iff.1 (X.dyadic_quadratic_valuation_bound.sg.reduction_ne_zero_of_even (m := 4) (by decide) four_ne_zero (chain_of_injective_reindexing ((4 : ℚ)⁻¹ • a)))
    rw [MatrixParameterBounds.reduction_eq_scaled_substitution X.dyadic_quadratic_valuation_bound, exists_homogeneous_polynomial_over_algebra, show 4 • (4 : ℚ)⁻¹ • a = a by module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := theta_order_of_nonvanishing k t' s fun a => by
    obtain ⟨b, o⟩ := theta_coefficient_bound_of_unit_shifts k' two (theta_character_norm_eq_one h) (fun a => (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.dyadic_quadratic_valuation_bound.ex, ComplexArithmetic.K.ex]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : auxiliary_index_type (Fin g) → FiniteRelationWitnesses (Fin g) 4 → R,
      (∀ a b, exists_homogeneous_polynomial_over_algebra 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b, exists_homogeneous_polynomial_over_algebra 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b) (4 • a)) * ϑ (4 • a + exists_coordinate_slice_degree_lt_three b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [exists_homogeneous_polynomial_over_algebra, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := ControlledFiberMap.embedding_substitution_identity X fx u
  simp only [v]
  refine (exists_nonzero_proportionality_factor hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by simpa only [v] using exists_nonzero_homogeneous_substitution k s' a)
    (by simpa only [v] using exists_nonzero_homogeneous_substitution k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : Equ_100} [NumberField L] {e : Alg_100 →+* ℂ} {E : ℚ → Alg_100} {g p : ℕ} (X : Ab L e E (Fin g)) [Fact p.Prime]
  {ε : Alg_100 →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_arg_11392 : 8 ∣ r)
include t r₀ h_arg_11392

theorem quotient_action_bound_of_not_dvd (u : PairedRepresentationBounds ε fun b : FiniteRelationWitnesses (Fin g) r => X.θ (exists_coordinate_slice_degree_lt_three b)) {τ} (f : padic_automorphism_condition ε 1 τ.1)
    (fx : group_condition_of_coprime X.Φ τ 32) {N} (n : ¬ p ∣ N) : group_condition_of_coprime X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := paired_bound_of_eight_dvd X t r₀ h_arg_11392 u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (BoundedCentralizerWitness.inj h (two_ne_zero_2 t) s prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b => (pow_one _).symm.trans (w b))).symm

theorem theta_residue_prime_condition (u : ∀ τ : compatible_group_actions L, padic_automorphism_condition ε 1 τ.1 → ∀ j, group_condition_of_coprime X.Φ τ (2 ^ j)) :
    PairedRepresentationBounds ε fun b : FiniteRelationWitnesses (Fin g) r => X.θ (exists_coordinate_slice_degree_lt_three b) := fun c => by
  obtain ⟨a, -, z, m⟩ := exists_nonvanishing_doubled_torsion_point X.measure_estimate_of_continuous_graph X.dyadic_quadratic_valuation_bound (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (exists_coordinate_slice_degree_lt_three c)).2
  obtain ⟨d, hd⟩ := PolynomialSystems.exists_relation_mod_adjoint r₀ (c := exists_coordinate_slice_degree_lt_three c + b) (by
    rw [smul_add]
    exact add_mem (PolynomialSystems.smul_coordinate_mem r₀ c) (adjoint_mem_of_dvd (.trans (by decide) h_arg_11392) hb))
  have := (period_matrix_intertwining_2 X.dyadic_quadratic_valuation_bound).affine_map_intertwines.eve_101 (exists_coordinate_slice_degree_lt_three d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul, theta_character_norm_eq_one (period_matrix_intertwining_2 X.dyadic_quadratic_valuation_bound), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (adjoint_mem_of_dvd (by decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end NumberFieldEmbeddings_1
