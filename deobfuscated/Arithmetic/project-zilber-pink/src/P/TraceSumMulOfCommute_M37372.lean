import P.StageBoundMono_M44305
import P.FiniteOfSeparatingValuations_M72322

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.has_prescribed_valuation_weights_1
open SiegelGeometry MvPolynomial Finset differentiable_function_integral_estimate PolynomialMatrix_4 PolynomialMatrix_4.U.arithmetic_family_polynomial_lifting
open is_admissible_matrix.period_block_projection (derivative_transformed_section)
variable {P κ : Type} [Fintype κ] {Y : Set P} {θ : P → κ → ℂ} {𝒯 : Finset (Finset κ)} {is_subalgebra_orbit_image : Set P → Prop} {V : Set P}

def intermediate_polynomial_condition_47 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 is_subalgebra_orbit_image b f, F.ProjectiveImageCriterion X θ 𝒯 → F.matrix_domain_condition X (F.exists_valuation_comparison_family θ) X → PolynomialMethods.ContainsSpecialLinear_1 b →
  Fintype.card κ ≤ b → theta_family_bound θ (F.dim X (F.exists_valuation_comparison_family θ) X) b X → Monotone f → (∀ x, PolynomialMethods.A 1 x ≤ f x) → polynomial_vanishing_on_lower_defect_sets X θ is_subalgebra_orbit_image f →
    number_field_degree_bounds X θ is_subalgebra_orbit_image fun δ => f^[3 * b + 9] (δ + b)
omit [Fintype κ] in
theorem polynomial_condition_mono {ω ω' : ℕ} (h : coordinate_lift_condition Y θ is_subalgebra_orbit_image ω V) (l : ω ≤ ω') : coordinate_lift_condition Y θ is_subalgebra_orbit_image ω' V :=
  ⟨h.1, h.2.1.trans l, fun W o => A.theta_family_bound.mono (h.2.2 W o) l⟩
theorem monotone_parameter_comparison (fx : ThetaLevelHypotheses) (hM : F.ProjectiveImageCriterion Y θ 𝒯) (sum_vanishes_iff_on_uniqueness_sets : F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) Y) {b : ℕ} {f : ℕ → ℕ} (hb : ContainsSpecialLinear_1 b) (hn : Fintype.card κ ≤ b)
    (hd : theta_family_bound θ (F.dim Y (F.exists_valuation_comparison_family θ) Y) b Y) (f1 : Monotone f) (pair_eq_code_of_equality : ∀ x, x ≤ f x) (exists_integral_regular_representation : polynomial_vanishing_on_lower_defect_sets Y θ is_subalgebra_orbit_image f) :
    number_field_degree_bounds Y θ is_subalgebra_orbit_image fun δ => (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) := by
  rintro δ V ⟨𝒢, g1, hV⟩
  beta_reduce
  have hE := A.block_normal_form_of_power_bound fx hM sum_vanishes_iff_on_uniqueness_sets (Nat.add_le_add_right hn 2) (A.theta_family_bound.mono hd (Nat.le_add_right b 2))
  have evr_100 : (b + 2) ^ A.transfer_of_algebraic_independent_images (Fintype.card κ) + 1 ≤ E 1 b := valuation_comparison_of_relations hb (Le.add (Le.pow (Le.add (.measure_singleton_eq_zero le_rfl) .exists_exponential_counting_parameters)
    (Le.mul (Le.pow .exists_exponential_counting_parameters (Le.mul (Le.add (.measure_singleton_eq_zero hn) .exists_exponential_counting_parameters) (Le.add (.measure_singleton_eq_zero hn) .exists_exponential_counting_parameters))) (Le.pow (Le.add (.measure_singleton_eq_zero hn) .exists_exponential_counting_parameters) .exists_exponential_counting_parameters))) .exists_exponential_counting_parameters)
  generalize (b + 2) ^ A.transfer_of_algebraic_independent_images (Fintype.card κ) = b₀ at hE evr_100
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn
  have h_le_5460 : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (bound_mono_right 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (le_expansion 1 x).trans (pair_eq_code_of_equality _)
  have blm_100 := le_expansion 1 b
  have u := exists_exponential_counting_parameters hb hn h_le_5460 f2 (blm_100.trans (Nat.le_add_left _ δ))
  have exi_122 : 65536 ≤ b := hb
  have sY : ∀ W, F.domain_pair_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W → W ⊆ Y := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun W (h : F.domain_pair_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W) => con_100 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, F.domain_pair_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, AnalyticFieldExtensions_2.power_series_evaluation_condition ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | F.domain_pair_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 le_one_sub_inv_mul =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, le_one_sub_inv_mul W h l⟩⟩
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := AnalyticFieldExtensions_2.extension_property_of_polynomial_property (AnalyticFieldExtensions_2.polynomial_condition_of_valuation_bounds AnalyticFieldExtensions_2.number_field_valuation_condition_holds_1 AnalyticFieldExtensions_2.number_field_valuation_condition_proved_1) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | F.domain_pair_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W}) (by omega) (by omega) h_le_5460 f2 (Set.forall_mem_image.2 bracket_quadratic_form_le) fun d p hd hp hR => by
      by_cases ex : ∃ W, F.domain_pair_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, tez_100, twm_100⟩ := ex
      obtain ⟨τ, hτ⟩ := tez_100.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := prime_ideal_extension_step fx hM hE (evr_100.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ tez_100 hτ) twm_100.le
        (eva_104 _ tez_100)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (definable_formula_exists_arrays W h) (eva_104 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩, ⟨σ, s1, s2⟩, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_integral_regular_representation _ V' v1 (A.theta_family_bound.mono (derivative_transformed_section v3) (le_expansion 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k mul_106).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (mul_106.totalDegree_le.trans shifted_commutator_sandwich_eq_zero)) (by omega) fun W h l => (eva_104 W h Θ k mul_106).2 ?_
        have c1 : W ⊆ V' := exists_finite_submodule_presentation v1.1 h.1.1 fun Q k a b => (eva_104 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine mul_vec_eq_zero_of_det_ne_zero W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (valuation_subring_le_of_center_le (definable_formula_exists_arrays W h) (eva_104 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, mul_106⟩, -⟩ := g1 P a
        exact (v2 P k mul_106).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (mul_106.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (eva_104 W h P k mul_106).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) W → F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) W' → BaseChangeCompatibility θ e r W → BaseChangeCompatibility θ e r W' → W = W' := fun a b c d =>
    (exists_finite_submodule_presentation b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (exists_finite_submodule_presentation a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | F.domain_pair_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W} := fun W h W' h' z => eq h.1 h'.1 (eva_104 W h) (z ▸ eva_104 W' h')
  have mem_subfield_of_algebraic_sequence : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (le_expansion 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u mem_subfield_of_algebraic_sequence ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := prime_ideal_extension_step fx hM hE (evr_100.trans ((Nat.le_add_left _ _).trans mem_subfield_of_algebraic_sequence)) e (bracket_quadratic_form_le W h) (AnalyticFieldExtensions_2.R.ideal_degree_condition_mono
    ((Nat.le_self_pow (by positivity) _).trans u) (matrix_submodule_bound_combined _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (eva_104 W h)
  · exact absurd (a3 _ W (sY W h) (definable_formula_exists_arrays W h) (eva_104 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (eva_104 W h) v2
    exact derivative_transformed_section v3

theorem trace_sum_mul_of_commute (fx : ThetaLevelHypotheses) : intermediate_polynomial_condition_47 := fun P κ _ Y θ 𝒯 is_subalgebra_orbit_image b f hM sum_vanishes_iff_on_uniqueness_sets hb hn hd f1 f2 exists_integral_regular_representation δ V c => by
  have pair_eq_code_of_equality : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (f2 x)
  have exi_122 : 65536 ≤ b := hb
  have e : ∀ x, b ≤ x → E 1 x ≤ f x := fun x l => (exponential_bound_le_ackermann (by omega) (by omega)).trans (f2 x)
  have it : ∀ k x, x ≤ f^[k] x := Function.id_le_iterate_of_id_le pair_eq_code_of_equality
  have u : ∀ k x y, x ≤ y → b ≤ y → (fun e => E 1 (f (E 1 e)))^[k] x ≤ f^[3 * k] y := fun k => by
    induction k with
    | zero => exact fun _ _ l _ => l
    | succ k ih =>
      intro x y l l'
      rw [Nat.mul_succ, Function.iterate_add_apply f, Function.iterate_succ_apply]
      exact ih _ _ ((bound_mono_right 1 (f1 ((bound_mono_right 1 l).trans (e y l')))).trans (e _ (l'.trans (it 2 y)))) (l'.trans (it 3 y))
  refine polynomial_condition_mono (monotone_parameter_comparison fx hM sum_vanishes_iff_on_uniqueness_sets hb hn hd f1 pair_eq_code_of_equality exists_integral_regular_representation δ V c) ((u _ _ (f^[3] (δ + b)) ?_ (le_add_self.trans (it 3 _))).trans_eq
    (Function.iterate_add_apply f _ 3 _).symm)
  have l : b ≤ f (δ + b) := le_add_self.trans (pair_eq_code_of_equality _)
  have h : Le 99 (f (δ + b)) (δ + E 1 b) := Le.add (.measure_singleton_eq_zero (le_self_add.trans (pair_eq_code_of_equality _))) (.measure_singleton_eq_zero ((e b le_rfl).trans (f1 le_add_self)))
  exact (valuation_comparison_of_relations (le_trans exi_122 l) h).trans ((e _ l).trans (pair_eq_code_of_equality _))
theorem theta_family_bound_dim (fx : ThetaLevelHypotheses) (hM : F.ProjectiveImageCriterion Y θ 𝒯) (h : F.matrix_domain_condition Y (F.exists_valuation_comparison_family θ) V) : ∃ ω, theta_family_bound θ (F.dim Y (F.exists_valuation_comparison_family θ) V) ω V := by
  classical
  suffices ∀ c : Fin (F.dim Y (F.exists_valuation_comparison_family θ) V + 2) → κ, ∃ k, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous k ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0 by
    choose k Q a b c using this
    exact ⟨univ.sup k, fun i => ⟨Q i, a i, ⟨⟨k i, le_sup (mem_univ i), b i⟩, fun _ => trivial⟩, c i⟩⟩
  intro c
  by_cases z : ∃ p ∈ V, θ p (c 0) ≠ 0
  swap
  · exact ⟨1, X 0, X_ne_zero 0, isHomogeneous_X ℂ 0, fun p m => (eval_X _).trans (by_contra fun n => z ⟨p, m, n⟩)⟩
  obtain ⟨Q, i⟩ := not_forall.1 fun i : F.ideal_coordinate_condition_1 (F.vanishing_of_homogeneous_saturation θ (c 0) V) (c ∘ Fin.succ) => Nat.not_succ_le_self _
    ((((fx.complex_norm_data κ _ (((fx.siegel_field _ _ Y θ 𝒯 hM).2 (c 0)).1 V h z).1).1 _).2 ⟨_, i⟩).trans ((fx.siegel_finiteness _ _ Y θ 𝒯 hM).2 V _ h z).ge)
  obtain ⟨i, n⟩ := Classical.not_imp.1 i
  refine ⟨_, rational_matrix_bound_base 0 (rename Fin.succ Q), fun e => n (MvPolynomial.funext fun x => ?_), homogenization_degree_successor _ _, eval_zero_of_saturation_mem (θ := fun p => θ p ∘ c)
    (mem_vanishingIdeal_iff.2 (Set.forall_mem_image.2 fun p m => ?_))⟩
  · have := (eval_weighted_degree_sum (c₀ := 0) (rename Fin.succ Q) (y := Fin.cons 1 x) one_ne_zero).1 (by rw [e, map_zero])
    rw [aeval_rename] at this
    exact ((congrArg (eval · Q) (_root_.funext fun i => (div_one (x i)).symm)).trans this).trans (map_zero _).symm
  · have := mem_vanishingIdeal_iff.1 i _ ⟨p, m, rfl⟩
    rw [aeval_rename] at this ⊢
    exact this
theorem exists_orbit_parameter_of_finite (fx : ThetaLevelHypotheses) (hM : F.ProjectiveImageCriterion Y θ 𝒯) (h : {W | F.domain_pair_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W}.Finite) : ∃ ω, coordinate_lift_condition Y θ is_subalgebra_orbit_image ω V := by
  choose! ω d using fun W (o : F.domain_pair_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W) => theta_family_bound_dim fx hM o.1
  obtain ⟨b, l⟩ := (h.image ω).bddAbove
  exact ⟨_ + b, h, le_self_add, fun W o => A.theta_family_bound.mono (d W o) ((l ⟨W, o, rfl⟩).trans le_add_self)⟩
theorem finite_orbit_parameters (fx : ThetaLevelHypotheses) (hM : F.ProjectiveImageCriterion Y θ 𝒯) (z : F.witt_lift_matrix_differential_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image) (h : F.Closed_1 Y (F.exists_valuation_comparison_family θ) V) :
    {W | F.domain_pair_condition Y (F.exists_valuation_comparison_family θ) is_subalgebra_orbit_image V W}.Finite := by
  obtain ⟨-, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -⟩ := fx.symplectic_shift _ _ _ (fx.siegel_finiteness _ _ Y θ 𝒯 hM).1
  obtain ⟨f, e⟩ := power_growth_estimate_of_le_pow V h
  refine (f.biUnion fun Z m => z Z m.1.1).subset fun W o => ?_
  obtain ⟨Z, m, s⟩ := (polynomial_bound_by_sixth_power _ f fun Z m => m.1.1.1).2 W o.1 (o.2.1.trans e.le)
  exact Set.mem_biUnion m ⟨o.1, s, fun W' a b c => o.2.2 W' a b (c.trans m.1.2)⟩
end ArithmeticAlgebra.has_prescribed_valuation_weights_1
