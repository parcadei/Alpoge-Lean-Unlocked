import P.ExistsColumnChoiceForDetProduct_M81000
import P.CubicSplittingBound_M23170

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PrimeIdealEstimates
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration polynomial_base
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : RingExtensionWithParameters p W m}
  {β : A →+* B}

theorem eventually_mem_span_over_subring (s : IsSaturated_1 p β) (q : (differential_lie_comparison_reindex p B).IsPrime) : (differential_lie_comparison_reindex p A).IsPrime :=
  (le_antisymm (fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) (finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence β) : (differential_lie_comparison_reindex p B).comap β = differential_lie_comparison_reindex p A) ▸ q.comap β
theorem exists_adic_lift_of_saturated (el : polynomial_integrality_principle) (hp : p.Prime) {η : R →+* S} (k : comm_ring_condition p S) (exists_unique_adic_variable_lift : ring_hom_condition_1 p η) (s : IsSaturated_1 p β) (a : IsAdicComplete (differential_lie_comparison_reindex p A) A)
    (b : IsAdicComplete (differential_lie_comparison_reindex p B) B) {x : R →+* A} {F : S →+* B} (e : F.comp η = β.comp x)
    (h : ∀ v, ∃ u, mk (differential_lie_comparison_reindex p B) (F v) = mk _ (β u)) : ∃ f : S →+* A, f.comp η = x ∧ β.comp f = F := by
  obtain ⟨g, hg⟩ := factorial_mem_prime_of_log_norm_bound s ((mk _).comp F) h
  have i : Function.Injective (map_mod_principal (p := p) β) :=
    Ideal.quotientMap_injective' fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))
  obtain ⟨f, ⟨rfl, f2⟩, -⟩ := el p R S A η hp k exists_unique_adic_variable_lift _ a (mem_span_singleton_self _) x g
    (RingHom.ext fun r => i ((DFunLike.congr_fun hg _).trans (congrArg (mk _) (DFunLike.congr_fun e r))))
  exact ⟨f, f2, (el p R S B η hp k exists_unique_adic_variable_lift _ b (mem_span_singleton_self _) (β.comp x) ((mk _).comp F) (congrArg (mk _).comp e)).unique
    ⟨RingHom.ext (DFunLike.congr_fun hg), congrArg β.comp f2⟩ ⟨rfl, e⟩⟩
theorem bounded_ratio_multiplier_of_joint_hypotheses {τ π l} (a : SurjectiveParabolicLieEndomorphism U T τ) (b : SurjectiveParabolicLieEndomorphism U V π) (e : RingHom.comp l τ = π) : SurjectiveParabolicLieEndomorphism T V l :=
  ⟨(a.sec_103 l).symm.trans (e ▸ b.1), fun i => by rw [← a.2, ← b.2, ← e]; rfl⟩
theorem uniform_polynomial_relations {π : U.S →+* V.S} {z s u} (k : u ∈ s) : TupleClosureAxioms π z s → TupleClosureAxioms π z {u} := fun ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, h⟩ =>
  ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, fun _ e => e ▸ h u k⟩
theorem exi_112 {n : ℕ} {x x' : R →+* A} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1) (d : ∀ r, (p : A) ∣ x r - x' r) :
    (p : A) ∣ ∑ l, x (u l) * x' (u' l) - 1 := by
  convert dvd_sub (prime_dvd_map x h) (Finset.dvd_sum (s := Finset.univ) fun l _ => (d (u' l)).mul_left (x (u l))) using 1
  simp only [map_sub, map_sum, map_mul, map_one, mul_sub, Finset.sum_sub_distrib]
  ring
theorem local_orbit_comparison (w : FourierJacobiConditions p W) (el : polynomial_integrality_principle) (ex : uni_109) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (e1 : analytic_polynomial_family_condition_2) (spe_100 : mv_polynomial_integrality) (sum_range_double_even_odd : translation_integral_polynomial_condition) {π} (a : SurjectiveParabolicLieEndomorphism U V π) (d : U.auxiliary_matrix_minor) (y : R →+* V.S)
    {ι : Type} [Fintype ι] (c : ι → R) {C : Subring (R ⧸ differential_lie_comparison_reindex p R)} (exists_unique_adic_variable_lift : C.subtype.Etale)
    (le : C ≤ .closure (Set.range fun i => mk _ (c i))) (s : IsSaturated_1 p β) (coeff_add_2 : IsAdicComplete (differential_lie_comparison_reindex p A) A)
    (valuation_det_le_of_span : IsAdicComplete (differential_lie_comparison_reindex p B) B) [Nontrivial B] (q : (differential_lie_comparison_reindex p A).IsPrime) {f : U.S →+* A} {F : V.S →+* B} (e : F.comp π = β.comp f)
    (h : ∀ r, ∃ u, (p : B) ∣ F (y r) - β u) (k : ∀ i, ∃ t r, IsUnit (f t) ∧ (p : V.S) ∣ π t * y (c i) - π r) :
    ∃ (U' V' : RingExtensionWithParameters p W m) (τ : U.S →+* U'.S) (ρ : V.S →+* V'.S) (ω : U'.S →+* V'.S) (f' : U'.S →+* A), SurjectiveParabolicLieEndomorphism U U' τ ∧ SurjectiveParabolicLieEndomorphism V V' ρ ∧
      SurjectiveParabolicLieEndomorphism U' V' ω ∧ U'.auxiliary_matrix_minor ∧ Nontrivial V'.S ∧ ρ.comp π = ω.comp τ ∧ f'.comp τ = f ∧ ∀ r, ∃ v, (p : V'.S) ∣ ρ (y r) - ω v := by
  choose t r t1 t2 using k
  have local_condition_of_not_dvd : IsUnit (f (∏ i, t i)) := by rw [map_prod]; exact IsUnit.prod_univ_iff.2 t1
  obtain ⟨U₁, π₁, a1, d1, u1, x1⟩ := exists_column_choice_for_det_product w e1 (∏ i, t i) d (fun n => q.ne_top (Ideal.eq_top_of_isUnit_mem _ (finite_scale_index.SelfAdjointLieProjection.witt_lift_of_coordinate_congruence f n) local_condition_of_not_dvd))
    (mem_span_singleton_self _) fun _ n => (mem_span_singleton.1 n).mul_left _
  obtain ⟨f₁, rfl⟩ := x1 A f coeff_add_2 local_condition_of_not_dvd
  obtain ⟨V₁, ρ₁, ω₁, evr_100, blm_100, def_100, deformed_anticommutator⟩ := prod_map_permuted_ratio w eval_eq_zero_of_aeval_eq_zero_of_indep spe_100 a a1
  obtain ⟨F₁, rfl, c1⟩ := deformed_anticommutator B F (β.comp f₁) valuation_det_le_of_span e.symm
  have j : ∀ x, ω₁ (π₁ x) = ρ₁ (π x) := DFunLike.congr_fun def_100
  obtain ⟨T, τ, l, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := uniform_points_of_dehomogenization_2 w ex el blm_100 (((sum_range_double_even_odd p W m U₁ w).2 V₁ ω₁ blm_100).2.2.1 d1 F₁.domain_nontrivial).1 C exists_unique_adic_variable_lift
    (map_mod_principal (ρ₁.comp y)) fun v n => ((Subring.closure_le (t := ((mk _).comp ω₁).range.comap (map_mod_principal (ρ₁.comp y)))).2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨o, ho⟩ := (isUnit_of_dvd_unit (map_dvd π₁ (Finset.dvd_prod_of_mem t (Finset.mem_univ i))) u1).exists_left_inv
      have := (prime_dvd_map ρ₁ (t2 i)).mul_left (ω₁ o)
      rw [map_sub, map_mul, ← j, ← j, mul_sub, ← mul_assoc, ← map_mul, ho, map_one, one_mul, ← map_mul] at this
      exact ⟨_, (conjugate_period_lattice_of_compatible_1.2 this).symm⟩) (le n)).imp fun _ => Eq.symm
  obtain ⟨f₂, rfl, lie_bracket_matrix_intertwine⟩ := exists_adic_lift_of_saturated el w.1 T.pad ((spe_100 p W m U₁ w).1 T τ g1) s coeff_add_2 valuation_det_le_of_span (x := f₁) (F := F₁.comp l)
    (by rw [RingHom.comp_assoc, g2, c1]) fun v => (level_subgroup_of_matrix_and_polynomial (((mk _).comp β).range.comap (map_mod_principal F₁))
      (fun u => ⟨f₁ u, congrArg (mk _) (DFunLike.congr_fun c1 u).symm⟩) (fun u => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
        exact (h u).imp fun _ n => (conjugate_period_lattice_of_compatible_1.2 n).symm) v).imp fun _ => Eq.symm
  obtain ⟨U₂, π₂, f₃, ist_101, ite_101, rfl⟩ := power_series_map_of_derivations w e1 coeff_add_2 q f₂
  obtain ⟨V₂, ρ₂, ω, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, cubic_parameter_bound⟩ := prod_map_permuted_ratio w eval_eq_zero_of_aeval_eq_zero_of_indep spe_100 (bounded_ratio_multiplier_of_joint_hypotheses g1 blm_100 g2) ist_101
  obtain ⟨F₂, -⟩ := cubic_parameter_bound B F₁ (β.comp f₃) valuation_det_le_of_span lie_bracket_matrix_intertwine
  have j' : ∀ x, ω (π₂ x) = ρ₂ (l x) := DFunLike.congr_fun tensor_valuation_bound
  exact ⟨U₂, V₂, π₂.comp (τ.comp π₁), ρ₂.comp ρ₁, ω, f₃, (a1.comp g1).comp ist_101, evr_100.comp derivation_coordinate_eq_sum, deriv_eq_sub_base_value, ite_101, F₂.domain_nontrivial,
    RingHom.ext fun u => ((j' _).trans (congrArg ρ₂ ((DFunLike.congr_fun g2 _).trans (j u)))).symm, rfl,
    fun u => (lift_compatibility_of_intertwining (mk _ u)).elim fun v n => ⟨π₂ v, by rw [j']; exact map_sub ρ₂ _ _ ▸ prime_dvd_map ρ₂ (conjugate_period_lattice_of_compatible_1.1 n)⟩⟩
theorem descend_subring_membership [Algebra A B] (i : Function.Injective (algebraMap A B)) {Z : Subring A} {x : R →+* A} (h : ∀ r, x r ∈ Z) {u : A}
    (k : IsAlgebraic ((algebraMap A B).comp x).range (algebraMap A B u)) : IsAlgebraic Z u := by
  obtain ⟨θ, e⟩ := invariant_siegel_family_of_exp_action (algebraMap Z B) (i.comp Subtype.val_injective) ((algebraMap A B).comp x).range.subtype
    (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, h r⟩, rfl⟩)
  exact (isAlgebraic_algebraMap_iff i).1 (k.ringHom_of_comp_eq θ (RingHom.id B) (.of_comp (f := algebraMap Z B) (by
    rw [← RingHom.coe_comp, e]; exact Subtype.val_injective)) e)
theorem algebraic_entries_of_mul_invertible [IsDomain B] {n : ℕ} {Z : Subring B} (h : ∀ a, β a ∈ Z) {g : transform_compatible n B} {k : transform_compatible n A} (d : β k.det ≠ 0)
    (a : ∀ i j, IsAlgebraic Z ((g * k.map β) i j)) (i j) : IsAlgebraic Z (g i j) := by
  have u : ∀ a, IsAlgebraic Z (β a) := fun a => isAlgebraic_algebraMap (⟨_, h a⟩ : Z)
  refine .of_mul (mem_nonZeroDivisors_of_ne_zero d) (u _) ?_
  rw [show β k.det * g i j = (g * k.map β * k.adjugate.map β) i j by
    rw [mul_assoc, show k.adjugate.map β = (k.map β).adjugate from β.map_adjugate k, mul_adjugate, mul_smul_comm, mul_one, β.map_det]
    rfl, Matrix.mul_apply]
  exact sum_mem (S := Subalgebra.algebraicClosure Z B) fun l _ => (a i l).mul (u _)
theorem valuation_subring_coordinate_criterion {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ} {g : transform_compatible n A} (h : ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) : RingBifiltration H μ g :=
  fun i j c => by_contra fun z => c.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (h i j z).2))
def ideal_polynomial_condition : Prop := uniform_paired_coordinate_condition fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], comm_ring_condition p A → RankedValueSpace.BoundedLieFiltration.PairedRepresentationBounds H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ PeriodPairCorrespondence p H μ σ N,
  RingBifiltration H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem homogeneous_gluing_base_change : ideal_polynomial_condition := fun _ _ H s => (lie_word_functional_of_index_bounds s).imp fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : growth_subalgebra.PairedRepresentationBounds H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.log_height_ratio_le),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.log_height_ratio_le), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.mem_of_coordinate_extension i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from growth_subalgebra.coeff_derivative_recurrence i] at this
      rw [growth_subalgebra.coeff_derivative_recurrence]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨exists_leibniz_correction (ring_bifiltration_diagonal_1 _) (valuation_subring_coordinate_criterion fun i j => not_imp_comm.1 ((γ.generated_le_weight_submonoid h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, map_integral_exponent_matrix_1, integral_exponent_matrix, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (dyadic_weighted_fiber_estimate ((γ.product_automorphism_of_fixed_vectors h).1.map j.mapMatrix)).isRegular⟩

end finite_scale_index.period_coordinate_list.PrimeIdealEstimates
