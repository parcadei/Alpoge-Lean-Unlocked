import P.SkewPairingOfTendsto_M48371
import P.ExistsResidueMatrixWitness_M17061

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open growth_subalgebra (G HomogeneousMonomialCircuit SeparatedWeightHypotheses)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : transform_compatible n A}
variable {T : Type} [CommRing T] {i : A →+* B} {φ : A →+* A} {ψ : B →+* B} {χ : T →+* T}

theorem pm (f : A →+* B) : differential_lie_comparison_reindex p A ≤ (differential_lie_comparison_reindex p B).comap f := (Ideal.span_singleton_le_iff_mem _).2 (by
  rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
theorem dependent_pair_germ_bound (z : (p : B) = 0) (f : A →+* B) : ∀ a ∈ differential_lie_comparison_reindex p A, f a = 0 := fun a g => by simpa [differential_lie_comparison_reindex, z] using pm f g
theorem ring_hom_condition_id : ring_hom_condition_1 p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem ring_hom_condition_comp {i' : B →+* T} (h : ring_hom_condition_1 p i) (h' : ring_hom_condition_1 p i') : ring_hom_condition_1 p (i'.comp i) :=
  let ⟨f, a, b⟩ := h; let ⟨f', a', b'⟩ := h'
  ⟨f'.comp f, RingHom.Etale.stableUnderComposition f f' a a', by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, b', RingHom.comp_assoc]⟩
theorem lift_mk_linear (l : Lift p φ) (i : A →+* B) (x) : mk (differential_lie_comparison_reindex p B) (i (φ x)) = mk _ (i x) ^ p := by
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub]; exact pm i (l x)
theorem ring_lift_unique_of_congruence (el : polynomial_integrality_principle) (hp : p.Prime) (P : comm_ring_condition p B) (e : ring_hom_condition_1 p i) (Q : comm_ring_condition p T) {z z' : B →+* T} (h : z.comp i = z'.comp i)
    (h' : (mk (differential_lie_comparison_reindex p T)).comp z = (mk _).comp z') : z = z' :=
  (el p _ _ T i hp P e _ Q.2 (Ideal.mem_span_singleton_self _) (z'.comp i) ((mk _).comp z') rfl).unique ⟨h', h⟩ ⟨rfl, rfl⟩
theorem comp_eq_of_restriction (el : polynomial_integrality_principle) (hp : p.Prime) (P : comm_ring_condition p B) (e : ring_hom_condition_1 p i) (Q : comm_ring_condition p T) (l : Lift p ψ) (l' : Lift p χ)
    (c : ψ.comp i = i.comp φ) {z : B →+* T} (c' : χ.comp (z.comp i) = (z.comp i).comp φ) : χ.comp z = z.comp ψ :=
  ring_lift_unique_of_congruence el hp P e Q (c'.trans (congrArg z.comp c).symm)
    (RingHom.ext fun x => (lift_mk_linear l' (RingHom.id T) (z x)).trans (lift_mk_linear l z x).symm)
theorem exists_compatible_lift_2 (el : polynomial_integrality_principle) (hp : p.Prime) (P : comm_ring_condition p B) (e : ring_hom_condition_1 p i) (l : Lift p φ) : ∃ ψ, Lift p ψ ∧ ψ.comp i = i.comp φ :=
  let ⟨ψ, ⟨a, b⟩, _⟩ := el p _ _ B i hp P e _ P.2 (Ideal.mem_span_singleton_self _) (i.comp φ) ((exists_residue_matrix_witness hp prime_cast_eq_zero_in_quotient).comp (mk _))
    (RingHom.ext fun x => (lift_mk_linear l i x).symm)
  ⟨ψ, fun x => Ideal.Quotient.eq.1 ((DFunLike.congr_fun a x).trans (map_pow (mk _) x p).symm), b⟩
theorem up (ex : uni_109) (P : comm_ring_condition p A) {f : A ⧸ differential_lie_comparison_reindex p A →+* T} (e : f.Etale) (group_action_of_lie_data : f.Finite) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
    (q : B →+* T) (r : T →+* B ⧸ differential_lie_comparison_reindex p B), comm_ring_condition p B ∧ ring_hom_condition_1 p i ∧ i.Finite ∧ Function.Surjective q ∧ q.comp i = f.comp (mk _) ∧
      r.comp q = mk _ := by
  obtain ⟨B, _, i, q, Q, s, k, c⟩ := ex p A T f P.1 e
  let E : (B ⧸ differential_lie_comparison_reindex p B) ≃+* T := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  have aeval_eq_zero_iff_of_prime_relation : E.symm.toRingHom.comp q = mk _ := RingHom.ext fun x => E.symm_apply_apply (mk _ x)
  have t : (E.symm.toRingHom.comp f).comp (mk _) = (mk _).comp i := by rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, aeval_eq_zero_iff_of_prime_relation]
  exact ⟨B, _, i, q, _, Q, ⟨_, RingHom.Etale.stableUnderComposition _ _ e (.of_bijective E.symm.bijective), t⟩, finite_of_finite_mod_prime i P.2 Q.2
    (t ▸ ((RingHom.Finite.of_surjective _ E.symm.surjective).comp group_action_of_lie_data).comp (.of_surjective _ Ideal.Quotient.mk_surjective)), s, c, aeval_eq_zero_iff_of_prime_relation⟩

structure BranchedFiberData (p : ℕ) (H : WeightedLieBasis n l) (Λ : growth_subalgebra.IntegralLieBracketBasis l) (φ : A →+* A) (u : transform_compatible n A) (j k : ℕ) (i : A →+* B) (ψ : B →+* B) (h : transform_compatible n B) :
    Prop where
  pad : comm_ring_condition p B
  exists_unique_adic_variable_lift : ring_hom_condition_1 p i
  fin : i.Finite
  affine_lie_morphism_of_torsion_fixed : Lift p ψ
  adjoint_commutator_estimate : ψ.comp i = i.comp φ
  aut : valuation_transform_condition H Λ h
  one : val_166 p j h 1
  eq : val_166 p k (h.map ψ * u.map i) h
  lie_bracket_intertwining : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 →
    ∃ f' : B →+* F, f'.comp i = f ∧ h.map f' ∈ G H ⊤ (⊤ : Subring F)
  un : ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε, comm_ring_condition p T → Lift p χ → χ.comp y = y.comp φ → valuation_transform_condition H Λ ε → val_166 p j ε 1 →
    val_166 p k (ε.map χ * u.map y) ε → ∃! z : B →+* T, z.comp i = y ∧ val_166 p k (h.map z) ε
theorem map_mul_eq_one_1 (f : A →+* B) : (1 : transform_compatible n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem BranchedFiberData.comp (el : polynomial_integrality_principle) (hp : p.Prime) {u h u' h'} {i' : B →+* T} (a : BranchedFiberData p H Λ φ u 0 k i ψ h) (b : BranchedFiberData p H Λ ψ u' k (k + 1) i' χ h')
    (e : u' * h = h.map ψ * u.map i) : BranchedFiberData p H Λ φ u 0 (k + 1) (i'.comp i) χ (h' * h.map i') := by
  have t : ∀ {S : Type} [CommRing S] {χ : S →+* S} {z : B →+* S} (ε : transform_compatible n S), χ.comp z = z.comp ψ →
      (ε * h.map z).map χ * u.map (z.comp i) = ε.map χ * u'.map z * h.map z := fun {S} _ χ z ε c => by
    have : (h.map z).map χ = (h.map ψ).map z := Matrix.ext fun _ _ => DFunLike.congr_fun c _
    rw [Matrix.map_mul, mul_assoc, mul_assoc, ← Matrix.map_mul (f := z), e, Matrix.map_mul, this]; rfl
  refine ⟨b.pad, ring_hom_condition_comp a.exists_unique_adic_variable_lift b.exists_unique_adic_variable_lift, b.fin.comp a.fin, b.affine_lie_morphism_of_torsion_fixed, (congrArg (·.comp i) b.adjoint_commutator_estimate).trans (congrArg i'.comp a.adjoint_commutator_estimate),
    siegel_arithmetic_action_mul b.aut (map_aeval_matrix a.aut _), valuation_endomorphism_zero, t h' b.adjoint_commutator_estimate ▸ matrix_action_mul_eq_comp b.eq valuation_endomorphism_refl, fun F _ _ f z => ?_, fun S _ χ y ε P l c v _ w => ?_⟩
  · obtain ⟨f, rfl, x⟩ := a.lie_bracket_intertwining F f z
    obtain ⟨f, rfl, x'⟩ := b.lie_bracket_intertwining F f z
    exact ⟨f, rfl, by rw [Matrix.map_mul]; exact mul_mem x' x⟩
  obtain ⟨z, ⟨rfl, determinant_product_equations_of_fintype⟩, graded_coordinate_value⟩ := a.un S χ y ε P l c v valuation_endomorphism_zero (charpoly_coeff_abs_le k.le_succ w)
  have c' := comp_eq_of_restriction el hp a.pad a.exists_unique_adic_variable_lift P a.affine_lie_morphism_of_torsion_fixed l a.adjoint_commutator_estimate c
  have az := map_aeval_matrix a.aut z
  obtain ⟨ε, v', rfl⟩ : ∃ ε', valuation_transform_condition H Λ ε' ∧ ε' * h.map z = ε := ⟨_, siegel_arithmetic_action_mul v (eval_fixed_of_mem az), nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries az)⟩
  rw [t ε c'] at w
  obtain ⟨z', ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, pair_condition_1⟩ := b.un S χ z ε P l c' v' (valuation_endomorphism_cancel_right (analytic_at_det_of_entries az) (by rw [one_mul]; exact valuation_endomorphism_condition_symm determinant_product_equations_of_fintype)) (valuation_endomorphism_cancel_right (analytic_at_det_of_entries az) w)
  refine ⟨z', ⟨congrArg (·.comp i) mixed_anticommutator_eq_scaled_delta, by rw [Matrix.map_mul]; exact matrix_action_mul_eq_comp y2 (mixed_anticommutator_eq_scaled_delta ▸ valuation_endomorphism_refl)⟩, fun h_loc_21597 ⟨x1, deformed_anticommutator⟩ => ?_⟩
  rw [Matrix.map_mul] at deformed_anticommutator
  have o := matrix_action_mul_eq_comp (map_derivation_matrix_eq_sum_1 b.one h_loc_21597) (valuation_endomorphism_refl (g := (h.map i').map h_loc_21597))
  rw [map_mul_eq_one_1, one_mul] at o
  obtain rfl : h_loc_21597.comp i' = z := graded_coordinate_value _ ⟨x1, valuation_endomorphism_trans (valuation_endomorphism_condition_symm o) (charpoly_coeff_abs_le k.le_succ deformed_anticommutator)⟩
  exact pair_condition_1 _ ⟨rfl, valuation_endomorphism_cancel_right (analytic_at_det_of_entries az) deformed_anticommutator⟩

def auxiliary_polynomial_substitution_1 (p k c : ℕ) (v : transform_compatible n A) : transform_compatible n A := (c : A) • 1 + (p : A) ^ k • v
theorem map_auxiliary_substitution (v : transform_compatible n A) (f : A →+* B) : (auxiliary_polynomial_substitution_1 p k c v).map f = auxiliary_polynomial_substitution_1 p k c (v.map f) := Matrix.ext fun a b => by
  simp [auxiliary_polynomial_substitution_1, one_apply, apply_ite f]
theorem matrix_congruence_iff_reduction_eq (r : IsRegular (p : A)) : val_166 p (k + 1) (auxiliary_polynomial_substitution_1 p k c g) (auxiliary_polynomial_substitution_1 p k c g') ↔ g.map (mk (differential_lie_comparison_reindex p A)) = g'.map (mk _) := by
  refine (forall₂_congr fun a b => ?_).trans Matrix.ext_iff
  rw [auxiliary_polynomial_substitution_1, auxiliary_polynomial_substitution_1, add_sub_add_left_eq_sub, ← smul_sub]
  exact (prime_pow_mul_mem_span_iff r).trans Ideal.Quotient.eq.symm
theorem rel (ex : uni_109) (el : polynomial_integrality_principle) (hp : p.Prime) (γ : SeparatedWeightHypotheses H A) (P : comm_ring_condition p A) (l : Lift p φ) {ι : Type} [Finite ι]
    (e : ∀ (T : Type) [CommRing T], transform_compatible n T → ι → transform_compatible n T)
    (nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (f : T →+* T') v s, e T' (v.map f) s = (e T v s).map f)
    {u u₀ u₁ w : transform_compatible n A} (eva_110 : u₀ * u₁ = 1)
    (st : ∀ (T : Type) [CommRing T] (y : A →+* T) v, (p : T) = 0 → (∀ s, e T v s = 0) → ∀ s, e T (v * u₀.map y + w.map y) s = 0)
    (ms : ∀ (T : Type) [CommRing T] (y : A →+* T) v, val_166 p (k + 1) (auxiliary_polynomial_substitution_1 p k c v * u.map y) (auxiliary_polynomial_substitution_1 p k c (v * u₀.map y + w.map y)))
    (xa : ∀ (T : Type) [CommRing T] (v : transform_compatible n T), SeparatedWeightHypotheses H T → comm_ring_condition p T →
      (valuation_transform_condition H Λ ((auxiliary_polynomial_substitution_1 p k c v).map (mk (span {(p : T) ^ (k + 1)}))) ↔ ∀ s, e _ (v.map (mk (differential_lie_comparison_reindex p T))) s = 0))
    (one : ∀ (T : Type) [CommRing T], val_166 p k 1 ((c : T) • (1 : transform_compatible n T)))
    (lie_bracket_intertwining : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 → ∃ v, (∀ s, e F v s = 0) ∧
      v.map (· ^ p) * u₀.map f + w.map f = v ∧ auxiliary_polynomial_substitution_1 p k c v ∈ G H ⊤ (⊤ : Subring F)) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : transform_compatible n B), BranchedFiberData p H Λ φ u k (k + 1) i ψ h := by
  obtain ⟨B₀, _, f, h₀, exists_unique_adic_variable_lift, group_action_of_lie_data, x0, e0, un⟩ := zero_locus_specialization_criterion hp prime_cast_eq_zero_in_quotient e nat (u := u₀.map (mk _)) (u' := u₁.map (mk _)) (w := w.map (mk _))
    (by rw [← Matrix.map_mul, eva_110, map_mul_eq_one_1]) fun T _ y v => st T (y.comp (mk _)) v (prime_cast_zero_of_map prime_cast_eq_zero_in_quotient y)
  obtain ⟨B, _, i, q, r, Q, et', h_loc_20384, sq, real_coordinate, aeval_eq_zero_iff_of_prime_relation⟩ := up ex P exists_unique_adic_variable_lift group_action_of_lie_data
  obtain ⟨ψ, h_loc_24435, h_loc_12373⟩ := exists_compatible_lift_2 el hp Q et' l
  obtain ⟨v, rfl⟩ : ∃ v : transform_compatible n B, v.map q = h₀ := by
    choose t ht using fun a b => sq (h₀ a b)
    exact ⟨of t, Matrix.ext ht⟩
  have exists_homogeneous_polynomial_over_algebra : v.map (mk (differential_lie_comparison_reindex p B)) = (v.map q).map r := by rw [← aeval_eq_zero_iff_of_prime_relation]; rfl
  obtain ⟨h, padic_series_coeff, hh⟩ := exists_congruent_valuation_transform (γ.map i) Q ((xa B v (γ.map i) Q).2 fun s => by rw [exists_homogeneous_polynomial_over_algebra, nat, x0, Matrix.map_zero _ (map_zero _)])
  have transfer_of_algebraic_independent_images : ∀ {T : Type} [CommRing T] {χ : T →+* T} (y : A →+* T) {ε x : transform_compatible n T}, comm_ring_condition p T → Lift p χ → val_166 p (k + 1) ε (auxiliary_polynomial_substitution_1 p k c x) →
      (val_166 p (k + 1) (ε.map χ * u.map y) ε ↔ (x.map (mk (differential_lie_comparison_reindex p T))).map (· ^ p) * u₀.map ((mk _).comp y) + w.map ((mk _).comp y) =
        x.map (mk _)) := fun {T} _ χ y ε x P l a => by
    have b := valuation_endomorphism_trans (matrix_action_mul_eq_comp (map_auxiliary_substitution x χ ▸ map_derivation_matrix_eq_sum_1 a χ) valuation_endomorphism_refl) (ms T y _)
    have : (x.map χ).map (mk (differential_lie_comparison_reindex p T)) = (x.map (mk (differential_lie_comparison_reindex p T))).map (· ^ p) := Matrix.ext fun _ _ => lift_mk_linear l (RingHom.id T) _
    rw [aeval_eq_zero_iff_linear_tests, aeval_eq_zero_iff_linear_tests.1 b, aeval_eq_zero_iff_linear_tests.1 a, ← aeval_eq_zero_iff_linear_tests, matrix_congruence_iff_reduction_eq P.1, Matrix.map_add _ (map_add _), Matrix.map_mul, this]; rfl
  refine ⟨B, _, i, ψ, h, Q, et', h_loc_20384, h_loc_24435, h_loc_12373, padic_series_coeff, valuation_endomorphism_trans (charpoly_coeff_abs_le k.le_succ hh) (valuation_endomorphism_trans (polynomial_subspace_action.2 ⟨v, rfl⟩) (valuation_endomorphism_condition_symm (one B))),
    (transfer_of_algebraic_independent_images i Q h_loc_24435 hh).2 ?_, fun F _ _ y z => ?_, fun T _ χ y ε Q' l' _ a o b => ?_⟩
  · have := map_frobenius_matrix_equation (u := u₀) (w := w) (y := f.comp (mk _)) e0 r
    rwa [← real_coordinate, ← RingHom.comp_assoc, aeval_eq_zero_iff_of_prime_relation, ← exists_homogeneous_polynomial_over_algebra] at this
  · obtain ⟨x, x1, deformed_anticommutator, cubic_parameter_bound⟩ := lie_bracket_intertwining F y z
    obtain ⟨s, ⟨s1, s2⟩, -⟩ := un F (Ideal.Quotient.lift _ y (dependent_pair_germ_bound z y)) x x1 deformed_anticommutator
    exact ⟨s.comp q, by rw [RingHom.comp_assoc, real_coordinate, ← RingHom.comp_assoc, s1]; rfl,
      by rw [map_eq_of_prime_congruence hh z, map_auxiliary_substitution]; exact (congrArg (auxiliary_polynomial_substitution_1 p k c) s2).symm ▸ cubic_parameter_bound⟩
  obtain ⟨x, rfl⟩ : ∃ x, ε = auxiliary_polynomial_substitution_1 p k c x := polynomial_subspace_action.1 (valuation_endomorphism_trans o (one T))
  obtain ⟨s, ⟨s1, s2⟩, exists_injective_matrix_extension⟩ := un _ (Ideal.quotientMap _ y (pm y)) _ ((xa T x (γ.map y) Q').1 (map_aeval_matrix a _)) ((transfer_of_algebraic_independent_images y Q' l' valuation_endomorphism_refl).1 b)
  obtain ⟨z, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, graded_coordinate_value⟩ := el p _ _ T i hp Q et' _ Q'.2 (Ideal.mem_span_singleton_self _) y (s.comp q)
    (by rw [RingHom.comp_assoc, real_coordinate, ← RingHom.comp_assoc, s1]; rfl)
  have t : ∀ z : B →+* T, val_166 p (k + 1) (h.map z) (auxiliary_polynomial_substitution_1 p k c x) ↔ v.map ((mk (differential_lie_comparison_reindex p T)).comp z) = x.map (mk _) := fun z => by
    rw [aeval_eq_zero_iff_linear_tests, aeval_eq_zero_iff_linear_tests.1 (map_derivation_matrix_eq_sum_1 hh z), ← aeval_eq_zero_iff_linear_tests, map_auxiliary_substitution, matrix_congruence_iff_reduction_eq Q'.1]; rfl
  refine ⟨z, ⟨determinant_product_equations_of_fintype, (t z).2 (by rw [map_zeta_ratio_inv_action]; exact s2)⟩, fun z' ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ => graded_coordinate_value _ ⟨?_, mixed_anticommutator_eq_scaled_delta⟩⟩
  have m : ((Ideal.quotientMap _ z' (pm z')).comp r).comp q = (mk (differential_lie_comparison_reindex p T)).comp z' := by rw [RingHom.comp_assoc, aeval_eq_zero_iff_of_prime_relation]; rfl
  rw [← m, exists_injective_matrix_extension ((Ideal.quotientMap _ z' (pm z')).comp r) ⟨Ideal.Quotient.ringHom_ext ?_, (congrArg (fun f : B →+* _ => v.map f) m).trans ((t z').1 y2)⟩]
  rw [RingHom.comp_assoc, ← real_coordinate, ← RingHom.comp_assoc, m, RingHom.comp_assoc, mixed_anticommutator_eq_scaled_delta]; rfl

end finite_scale_index.period_coordinate_list.PolynomialIdeal_4
