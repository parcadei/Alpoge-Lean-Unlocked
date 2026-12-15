import P.LocalSubgroupBounds_M35399
import P.ArithmeticAction_M89826

set_option autoImplicit false

noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.TorsionUniformization_1
open Polynomial finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators

variable {T : CompatibleLevelOperators}
structure commutator_eq_pairing_smul (m : T.PadicComplexRealization) where
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [isi_100 : IsIntegrallyClosed H]
  ev : T.X → H →ₐ[ℂ] ℂ
  inj : ∀ f g, (∀ x, ev x f = ev x g) → f = g
  transfer_invariant_valuation_predicate : ∀ f, ∃ (N : ℕ) (g : ℕ → H), (∀ j, SurjectiveParabolicLieEndomorphism j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  inc : ∀ f, ∃ F, ∀ x, ev x F = T.ev x f
  eventually_analytic_orbit_relation : ∀ (g : T.G) f, ∃ F, ∀ x, ev x F = ev (g⁻¹ • x) f
  full : ∀ j f, SurjectiveParabolicLieEndomorphism j (ev · f) → (∀ g ∈ m.Γ, ∀ x, ev (g • x) f = ev x f) →
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, ev x f = ∑ i, c i * T.ev x (b i)
  zero_free_polydisc_iff_ring_bifiltration : ∀ A ≤ m.Γ, ∀ x, ∀ g ∈ m.Γ, g ∉ A → ∃ f, (∀ a ∈ A, ∀ y, ev (a • y) f = ev y f) ∧ ev (g • x) f ≠ ev x f
attribute [instance] commutator_eq_pairing_smul.ring commutator_eq_pairing_smul.dom commutator_eq_pairing_smul.alg commutator_eq_pairing_smul.isi_100
namespace commutator_eq_pairing_smul
variable {m : T.PadicComplexRealization} (h : commutator_eq_pairing_smul m)

theorem exists_evaluation_preserving_hom : ∃ i : T.R →+* h.H, ∀ f x, h.ev x (i f) = T.ev x f := by
  choose i e using h.inc
  exact ⟨⟨⟨⟨i, h.inj _ _ (by simp [e])⟩, fun a b => h.inj _ _ (by simp [e])⟩, h.inj _ _ (by simp [e]),
    fun a b => h.inj _ _ (by simp [e])⟩, e⟩

theorem exists_action_compatible_with_evaluation : ∃ _ : MulSemiringAction T.G h.H, ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := by
  choose i e using h.eventually_analytic_orbit_relation
  let _ : SMul T.G h.H := ⟨i⟩
  replace e : ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := e
  exact ⟨{ one_smul f := h.inj _ _ (by simp [e]), mul_smul a b f := h.inj _ _ (by simp [e, mul_smul])
           smul_zero g := h.inj _ _ (by simp [e]), smul_add g a b := h.inj _ _ (by simp [e])
           smul_one g := h.inj _ _ (by simp [e]), smul_mul g a b := h.inj _ _ (by simp [e]) }, e⟩

instance : Algebra T.R h.H := h.exists_evaluation_preserving_hom.choose.toAlgebra
instance : MulSemiringAction T.G h.H := h.exists_action_compatible_with_evaluation.choose

theorem eval_algebra_map (f : T.R) (x : T.X) : h.ev x (algebraMap T.R h.H f) = T.ev x f :=
  h.exists_evaluation_preserving_hom.choose_spec f x

theorem eval_chart_coordinate (g : T.G) (f : h.H) (x : T.X) : h.ev x (g • f) = h.ev (g⁻¹ • x) f :=
  h.exists_action_compatible_with_evaluation.choose_spec g f x

instance : IsScalarTower Alg_100 T.R h.H := .of_algebraMap_eq fun c => h.inj _ _ fun x =>
  ((h.ev x).commutes c.1).trans (((T.ev x).commutes c).symm.trans (h.eval_algebra_map _ x).symm)
instance : SMulCommClass T.G ℂ h.H := ⟨fun g c f => h.inj _ _ fun x => by simp [eval_chart_coordinate]⟩
instance : FaithfulSMul T.R h.H := (faithfulSMul_iff_algebraMap_injective ..).2 fun a b e => eq_of_agree_on_eigenvectors fun x => by
  rw [← h.eval_algebra_map, e, h.eval_algebra_map]

theorem smul_algebra_map (g : T.G) (f : T.R) : g • algebraMap T.R h.H f = algebraMap T.R h.H (T.ρ g f) :=
  h.inj _ _ fun x => by rw [eval_chart_coordinate, eval_algebra_map, eval_algebra_map, eval_action]

theorem scheme_point_criterion_of_finite_type {P Q : h.H[X]} (e : ∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = Q.eval₂ (h.ev x : h.H →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => h.inj _ _ fun x => by
    have := eq_of_infinite_eval_eq (P.map (h.ev x : h.H →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((e x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this

theorem recursive_weight_bound : ∃ γ : h.H →+* h.H[X], (∀ j f, SurjectiveParabolicLieEndomorphism j (h.ev · f) → γ f = monomial j f) ∧ (∀ f, γ (algebraMap T.R _ f) =
    (T.recursive_weight_bound f).map (algebraMap T.R _)) ∧ ∀ f, (∀ g : T.G, γ (g • f) = g • γ f) ∧ (∀ j, SurjectiveParabolicLieEndomorphism j (h.ev · ((γ f).coeff j))) ∧
      f = ∑ j ∈ Finset.range ((γ f).natDegree + 1), (γ f).coeff j := by
  have : ∀ f, ∃ P : h.H[X], (∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = h.ev (s • x) f) ∧ ∀ j, SurjectiveParabolicLieEndomorphism j (h.ev · (P.coeff j)) :=
    fun f => by
      obtain ⟨N, g, a, rfl⟩ := h.transfer_invariant_valuation_predicate f
      refine ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => ?_, fun j => ?_⟩
      · simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl
      · simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
        split_ifs
        exacts [a j, fun _ _ => by simp]
  choose γ e d using this
  refine ⟨⟨⟨⟨γ, h.scheme_point_criterion_of_finite_type fun x s => by simp [e]⟩, fun a b => h.scheme_point_criterion_of_finite_type fun x s => by simp [e]⟩, h.scheme_point_criterion_of_finite_type fun x s => by simp [e],
    fun a b => h.scheme_point_criterion_of_finite_type fun x s => by simp [e]⟩, fun j f k => h.scheme_point_criterion_of_finite_type fun x s => (e f x s).trans ?_,
    fun f => h.scheme_point_criterion_of_finite_type fun x s => (e _ x s).trans ?_, fun f => ⟨fun g => h.scheme_point_criterion_of_finite_type fun x s => (e _ x s).trans ?_, d f, h.inj _ _ fun x => ?_⟩⟩
  · rw [eval₂_monomial, mul_comm]; exact k s x
  · rw [eval_algebra_map, eval₂_map, ← eval_weight_polynomial, show (h.ev x : h.H →+* ℂ).comp (algebraMap T.R h.H) = T.ev x from RingHom.ext (h.eval_algebra_map · x)]
  · rw [eval_chart_coordinate, T.adjoint_commutator_estimate, ← e, smul_eq_map, eval₂_map, show (h.ev x : h.H →+* ℂ).comp (MulSemiringAction.toRingHom T.G h.H g) =
      h.ev (g⁻¹ • x) from RingHom.ext (h.eval_chart_coordinate g · x)]
    rfl
  · simpa [eval₂_eq_sum_range] using (e f x 1).symm

theorem invariant_mem_span_algebra_map {f : h.H} (k : ∀ g : m.Γ, g • f = f) : f ∈ Submodule.span ℂ (Set.range (algebraMap T.R h.H)) := by
  obtain ⟨γ, -, -, e⟩ := h.recursive_weight_bound
  rw [(e f).2.2]
  refine sum_mem fun j _ => ?_
  obtain ⟨l, c, b, q⟩ := h.full j _ ((e f).2.1 j) fun g a x => by
    rw [← inv_inv g, ← eval_chart_coordinate, ← coeff_smul, ← (e f).1, show g⁻¹ • f = f from k ⟨_, inv_mem a⟩]
  rw [h.inj ((γ f).coeff j) (∑ i, c i • algebraMap T.R h.H (b i)) fun x => by simp [q, eval_algebra_map]]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

abbrev LieRepresentationData := integralClosure T.R h.H
instance : MulSemiringAction T.G h.LieRepresentationData where
  smul g f := ⟨g • f.1, IsIntegral.map_of_comp_eq (T.ρ g : T.R →+* T.R) (MulSemiringAction.toRingHom T.G h.H g)
    (RingHom.ext fun a => (h.smul_algebra_map g a).symm) f.2⟩
  one_smul f := Subtype.ext (one_smul T.G f.1)
  mul_smul a b f := Subtype.ext (mul_smul a b f.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a b := Subtype.ext (smul_add g a.1 b.1)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g a b := Subtype.ext (smul_mul' g a.1 b.1)
instance : SMulCommClass T.G Alg_100 h.LieRepresentationData := ⟨fun g c f => Subtype.ext (smul_comm g c.1 f.1)⟩
instance : IsIntegrallyClosed h.LieRepresentationData := .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ h.H
def mul_mem_of_compatible_extension : h.LieRepresentationData →ₐ[Alg_100] h.H := h.LieRepresentationData.val.restrictScalars Alg_100
def map_eval_rename_1 (x : T.X) : h.LieRepresentationData →ₐ[Alg_100] ℂ := ((h.ev x).restrictScalars Alg_100).comp h.mul_mem_of_compatible_extension

theorem polynomial_ideal_complexity_bound (f : h.LieRepresentationData) : IsIntegral (m.A ⊤ ⊤) f.1 :=
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.is_integral_over_top⟩
  isIntegral_trans _ f.2

theorem mem_of_iterate_smul_relation (f : h.LieRepresentationData) : (MulAction.orbit m.Γ f.1).Finite := by
  obtain ⟨P, p1, p2⟩ := h.polynomial_ideal_complexity_bound f
  refine (P.rootSet_finite h.H).subset fun _ ⟨g, e⟩ => e ▸ p1.mem_rootSet.2 ?_
  have := hom_eval₂ P (algebraMap _ _) (MulSemiringAction.toRingHom T.G h.H g.1) f.1
  rw [p2, map_zero, show RingHom.comp _ _ = algebraMap (m.A ⊤ ⊤) h.H from RingHom.ext fun a =>
    (h.smul_algebra_map g.1 a.1).trans (congrArg _ (m.mem_of_mem_function_space a.2 _ g.2))] at this
  exact this.symm

theorem exists_algebraic_specialization_unit (T : CompatibleLevelOperators) : Nonempty T.X :=
  by_contra fun n => T.denominator_ne_zero_and_spec.1 (hypersurface_adjoint_relation fun x => (n ⟨x⟩).elim)

theorem den {f : h.LieRepresentationData} (k : ∀ x, m.cartier_image_condition Alg_100 x → h.map_eval_rename_1 x f = 0) : f = 0 := by_contra fun n => by
  obtain ⟨a, a0, b, e⟩ := (h.polynomial_ideal_complexity_bound f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero fun z => n (Subtype.ext z))
  obtain ⟨P, p⟩ := (Algebra.adjoin_range_eq_range_aeval Alg_100 m.z).le ((m.full _).1 (m.mem_of_mem_function_space a.2))
  obtain ⟨x₀⟩ := exists_algebraic_specialization_unit T
  obtain ⟨c, hc, u⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x₀, rfl⟩).1
  obtain ⟨w, tez_100, twm_100⟩ := exists_specialization_aeval_ne_zero m.z (P := P * ∏ i ∈ c.support, .X i) (by
    rw [map_mul, map_prod]
    exact mul_ne_zero (fun z => a0 (Subtype.ext (p.symm.trans z))) (Finset.prod_ne_zero_iff.2 fun i hi z => u i hi (by
      rw [MvPolynomial.aeval_X] at z; simp [z])))
  have coeff_add_2 : ∀ Q : MvPolynomial m.κ Alg_100, MvPolynomial.aeval (fun i => (w i : ℂ)) Q = algebraMap Alg_100 ℂ (MvPolynomial.aeval w Q) :=
    MvPolynomial.aeval_algebraMap_apply ℂ w
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at tez_100
  obtain ⟨x, hx⟩ := (m.homogeneous_system_of_integral_extension fun i => (w i : ℂ)).2 ⟨⟨c, hc, fun i hi => by simpa using tez_100.2 i hi⟩, fun Q q => by rw [coeff_add_2, twm_100 Q q, map_zero]⟩
  have z : h.ev x f.1 = 0 := k x fun i => congrFun hx i ▸ (w i).2
  refine tez_100.1 ((map_eq_zero (algebraMap Alg_100 ℂ)).1 ?_)
  rw [← coeff_add_2, hx, ← MvPolynomial.comp_aeval_apply, show MvPolynomial.aeval m.z P = a.1 from p, ← h.eval_algebra_map,
    show algebraMap T.R h.H a.1 = _ from e, map_mul, z, zero_mul]

theorem algebraic_dependence_over_tower (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.LieRepresentationData) (e : ∑ i ∈ s, c i • h.mul_mem_of_compatible_extension (y i) = 0) (Λ : ℂ →ₗ[Alg_100] Alg_100) :
    ∑ i ∈ s, Λ (c i) • y i = 0 := h.den fun x k => by
  have l : m.A ⊤ ⊤ ≤ Alg_100.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ) :=
    m.generated_subring_le (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ Alg_100)) c.2) k
  have v : ∀ f, ∃ a : Alg_100, h.map_eval_rename_1 x f = a := fun f => ⟨⟨_, mem_algebraicClosure_iff.2 ((IsIntegral.map_of_comp_eq (T := Alg_100)
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict Alg_100 fun a => l a.2) (h.ev x : h.H →+* ℂ)
    (RingHom.ext fun a => (h.eval_algebra_map a.1 x).symm) (h.polynomial_ideal_complexity_bound f)).isAlgebraic.restrictScalars ℚ)⟩, rfl⟩
  choose v wed_100 using v
  have z : ∑ i ∈ s, v (y i) • c i = 0 := by
    have := congrArg (h.ev x) e
    rw [map_sum, map_zero] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_smul, show h.ev x (h.mul_mem_of_compatible_extension _) = _ from wed_100 _]; exact mul_comm _ _).trans this
  rw [map_sum, ← show algebraMap Alg_100 ℂ (Λ (∑ i ∈ s, v (y i) • c i)) = 0 by rw [z, map_zero, map_zero], map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, wed_100, smul_eq_mul, map_mul, mul_comm]; rfl

theorem invariant_mem_algebra_map_range {f : h.LieRepresentationData} (k : ∀ g : m.Γ, g • f = f) : f ∈ Set.range (algebraMap T.R h.LieRepresentationData) := by
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h.invariant_mem_span_algebra_map (f := f.1) fun g => congrArg Subtype.val (k g))
  obtain ⟨Λ, l⟩ := (Algebra.linearMap Alg_100 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := h.algebraic_dependence_over_tower _ c.support.insertNone (·.elim 1 c) (·.elim (-f) (algebraMap T.R h.LieRepresentationData)) (by
    rw [Finset.sum_insertNone]; exact (congrArg₂ (· + ·) (one_smul _ _) e).trans (neg_add_cancel _)) Λ
  rw [Finset.sum_insertNone, Option.elim_none, show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul, Option.elim_none,
    neg_add_eq_zero] at this
  exact ⟨∑ a ∈ c.support, Λ (c a) • a, ((map_sum (IsScalarTower.toAlgHom Alg_100 T.R h.LieRepresentationData) _ _).trans
    (Finset.sum_congr rfl fun a _ => map_smul _ _ _)).trans this.symm⟩

def NumberFieldGenerationBounds : Set (Subgroup T.G) := {A | ∃ B ∈ T.Op, ∃ E : Finset h.LieRepresentationData, B ⊓ ⨅ f : E, MulAction.stabilizer T.G f.1 ≤ A}
variable {A : Subgroup T.G}

theorem exists_common_coordinate_indexing (o : A ∈ h.NumberFieldGenerationBounds) : A.relIndex m.Γ ≠ 0 := fun z => by
  obtain ⟨B, b, E, l⟩ := o
  refine Subgroup.relIndex_inf_ne_zero (m.op.2 B b) (Subgroup.relIndex_iInf_ne_zero fun f : E => ?_)
    (Subgroup.relIndex_eq_zero_of_le_left l z)
  rw [Subgroup.relIndex, show (MulAction.stabilizer T.G f.1).subgroupOf m.Γ = MulAction.stabilizer m.Γ f.1.1 from
    Subgroup.ext fun g => Subtype.ext_iff (a1 := g.1 • f.1) (a2 := f.1), MulAction.index_stabilizer]
  exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (h.mem_of_iterate_smul_relation _)

theorem gen (o : A ∈ h.NumberFieldGenerationBounds) {W : Type} [AddCommGroup W] [Module Alg_100 W] (e : h.LieRepresentationData →ₗ[Alg_100] W) (k : ∀ g ∈ m.Γ, g ∉ A →
    ∃ v, (∀ a ∈ A ⊓ m.Γ, a • v = v) ∧ e (g • v) ≠ e v) : ∃ v : h.LieRepresentationData, (∀ g : m.Γ, g.1 ∈ A → g • v = v) ∧
      ∀ g : m.Γ, e (g • v) = e v → g.1 ∈ A :=
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨h.exists_common_coordinate_indexing o⟩
  finite_index_fixed_vector_separation ((DistribMulAction.toModuleEnd Alg_100 h.LieRepresentationData).comp m.Γ.subtype) (A.subgroupOf m.Γ) e fun g n =>
    (k g g.2 n).imp fun _ t => ⟨fun a b => t.1 a ⟨b, a.2⟩, t.2⟩

theorem exists_primitive_residue_multiple (o : A ∈ h.NumberFieldGenerationBounds) : ∃ v : h.LieRepresentationData, ∀ g : m.Γ, g • v = v → g.1 ∈ A := by
  obtain ⟨B, b, E, l⟩ := o
  refine (h.gen ⟨B, b, E, le_rfl⟩ .id fun g a n => by_contra fun k => n ?_).imp fun v t g e => l (t.2 g e)
  push Not at k
  obtain ⟨x⟩ := exists_algebraic_specialization_unit T
  refine Subgroup.mem_inf.2 ⟨B.inv_mem_iff.1 (m.mem_of_fixed_evaluations ((T.up B b).2.1 _ m.op.1) inf_le_right (inv_mem a) (x := x) fun f q => ?_).1,
    Subgroup.mem_iInf.2 fun f => k _ fun a t => Subgroup.mem_iInf.1 t.1.2 f⟩
  rw [← h.eval_algebra_map, ← h.eval_algebra_map, ← eval_chart_coordinate]
  exact congrArg (h.map_eval_rename_1 x) (k (algebraMap T.R h.LieRepresentationData f) fun a t => Subtype.ext ((h.smul_algebra_map a f).trans (congrArg _ (q a ⟨t.1.1, t.2⟩))))

theorem exists_representation_linear_combination (o : A ∈ h.NumberFieldGenerationBounds) {f : h.H} (k : ∀ a ∈ A, a • f = f) : ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.LieRepresentationData),
    f = ∑ i ∈ s, c i • h.mul_mem_of_compatible_extension (y i) := by
  obtain ⟨θ, t⟩ := h.exists_primitive_residue_multiple o
  obtain ⟨P, -, -, -, p1, p2, projection_eq_of_bracket_eq_zero⟩ := polynomial_growth_and_local_extension (h.mem_of_iterate_smul_relation θ)
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := projection_eq_of_bracket_eq_zero f fun g e => k _ (t g (Subtype.ext e))
  have fin : (MulAction.orbit m.Γ f).Finite := Set.finite_of_ncard_ne_zero (by
    rw [← MulAction.index_stabilizer]
    exact fun z => h.exists_common_coordinate_indexing o (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun g a => k _ a)))
  obtain ⟨M, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, -⟩ := polynomial_growth_and_local_extension fin
  have sp : ∀ (N : h.H[X]), (∀ g : m.Γ, g • N = N) → ∀ i (b : h.LieRepresentationData), N.coeff i * b.1 ∈ Submodule.span ℂ (Set.range h.mul_mem_of_compatible_extension) :=
    fun N n i b => (Submodule.span_le (p := (Submodule.span ℂ (Set.range h.mul_mem_of_compatible_extension)).comap (LinearMap.mulRight ℂ b.1))).2
      (by rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨algebraMap T.R h.LieRepresentationData a * b, rfl⟩)
      (h.invariant_mem_span_algebra_map fun g => congrArg (coeff · i) (n g))
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (spec h.mul_mem_of_compatible_extension h.algebraic_dependence_over_tower
    (D := ⟨_, (p2 h.LieRepresentationData.toSubring fun g => (g • θ).2).1⟩) (p1 _ (RingHom.id _) fun _ => id)
    (((mul_comm _ _).trans definable_formula_exists_arrays.symm).symm.subst (motive := (· ∈ Submodule.span ℂ (Set.range h.mul_mem_of_compatible_extension))) (by
      rw [eval_eq_sum_range]; exact sum_mem fun i _ => sp Q bracket_quadratic_form_le i (θ ^ i))) m1 (fun i => mul_one (M.coeff i) ▸ sp M dot_product_singleton_words i 1) ad_cube_apply_eq_ad_apply)
  exact ⟨_, _, _, id, e.symm⟩

theorem fixed_of_intertwining_injective (o : A ∈ h.NumberFieldGenerationBounds) {f : h.H} (k : ∀ a ∈ A, a • f = f) : f ∈ Submodule.span ℂ (h.mul_mem_of_compatible_extension '' {y | ∀ (L : h.H →ₗ[ℂ] h.H)
    (L' : h.LieRepresentationData →ₗ[Alg_100] h.LieRepresentationData), (∀ b, h.mul_mem_of_compatible_extension (L' b) = L (h.mul_mem_of_compatible_extension b)) → L f = f → L' y = y}) := by
  obtain ⟨ι, s, c, y, e⟩ := h.exists_representation_linear_combination o k
  refine Submodule.span_mono ?_ (e.symm.subst (motive := (· ∈ Submodule.span ℂ _)) (exists_large_orbit_image_subset.deriv_eq_sum_of_weighted_sum (k := Alg_100) s c fun i => h.mul_mem_of_compatible_extension (y i)))
  rintro _ ⟨Λ, rfl⟩
  refine ⟨∑ i ∈ s, Λ (c i) • y i, fun L L' l q => ?_, by simp only [map_sum, map_smul, algebraMap_smul]⟩
  have := h.algebraic_dependence_over_tower ι s c (fun i => L' (y i) - y i) (by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, l, ← map_smul L, ← map_sum L, ← e, q, sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this

theorem coefficient_property_of_finite_expansion (o : A ∈ h.NumberFieldGenerationBounds) (l : A ≤ m.Γ) {g : T.G} (a : g ∈ m.Γ) (x : T.X)
    (k : ∀ v : h.LieRepresentationData, (∀ a ∈ A, a • v = v) → h.map_eval_rename_1 (g • x) v = h.map_eval_rename_1 x v) : g ∈ A := by_contra fun n => by
  obtain ⟨f, f1, f2⟩ := h.zero_free_polydisc_iff_ring_bifiltration A l x g a n
  have q : ∀ a ∈ A, a • f = f := fun a b => h.inj _ _ fun y => (h.eval_chart_coordinate ..).trans (f1 _ (inv_mem b) y)
  refine f2 ((Submodule.span_le (p := LinearMap.eqLocus (h.ev (g • x)).toLinearMap (h.ev x).toLinearMap)).2 ?_ (h.fixed_of_intertwining_injective o q))
  rintro _ ⟨y, t, rfl⟩
  exact k y fun a b => t (DistribMulAction.toModuleEnd ℂ h.H a) (DistribMulAction.toModuleEnd Alg_100 h.LieRepresentationData a) (fun _ => rfl) (q a b)

theorem exists_column_choice_for_det_product (x : T.X) (a b : h.LieRepresentationData) : ∃ θ : h.LieRepresentationData, (∃ P : T.R[X], aeval θ P = 0 ∧ (h.map_eval_rename_1 x : h.LieRepresentationData →+* ℂ) (aeval θ P.derivative) ≠ 0) ∧
    a ∈ Moc_103 (R := T.R) (h.map_eval_rename_1 x : h.LieRepresentationData →+* ℂ) θ ∧ b ∈ Moc_103 (R := T.R) (h.map_eval_rename_1 x : h.LieRepresentationData →+* ℂ) θ := by
  classical
  have o : _ ∈ h.NumberFieldGenerationBounds := ⟨m.Γ, m.op.1, {a, b}, le_rfl⟩
  obtain ⟨θ, t1, t2⟩ := h.gen o (h.map_eval_rename_1 x).toLinearMap fun g c n => by_contra fun k => n (inv_mem_iff.1
    (h.coefficient_property_of_finite_expansion o inf_le_left (inv_mem c) x fun v q => (h.eval_chart_coordinate g v.1 x).symm.trans (by_contra fun z => k ⟨v, fun a t => q a t.1, z⟩)))
  obtain ⟨P, -, p1, p2, projection_eq_of_bracket_eq_zero, -, transpose_mul_form_eq_form_mul⟩ := polynomial_growth_and_local_extension (G := m.Γ) (θ := θ) (((h.mem_of_iterate_smul_relation θ).preimage Subtype.val_injective.injOn).subset
    fun _ ⟨g, e⟩ => ⟨g, congrArg Subtype.val e⟩)
  have affine_lie_morphism_of_torsion_fixed : ∀ N : h.LieRepresentationData[X], (∀ g : m.Γ, g • N = N) → ∃ N₀ : T.R[X], N₀.map (algebraMap _ _) = N := fun N n =>
    (lifts_iff_coeff_lifts _).2 fun i => h.invariant_mem_algebra_map_range fun g => congrArg (coeff · i) (n g)
  obtain ⟨P, rfl⟩ := affine_lie_morphism_of_torsion_fixed P p1
  simp only [derivative_map, eval_map_algebraMap] at p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul
  have u := projection_eq_of_bracket_eq_zero ℂ (h.map_eval_rename_1 x : h.LieRepresentationData →+* ℂ) fun g e => t1 g (t2 g e)
  have k : ∀ f ∈ ({a, b} : Finset h.LieRepresentationData), f ∈ Moc_103 (R := T.R) (h.map_eval_rename_1 x : h.LieRepresentationData →+* ℂ) θ := fun f c => by
    obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := transpose_mul_form_eq_form_mul f fun g e => Subgroup.mem_iInf.1 (t2 g (congrArg _ e)).2 ⟨f, c⟩
    obtain ⟨Q, rfl⟩ := affine_lie_morphism_of_torsion_fixed Q bracket_quadratic_form_le
    exact ⟨_, Q, u, definable_formula_exists_arrays.symm.trans (eval_map_algebraMap _ _)⟩
  exact ⟨θ, ⟨P, p2, u⟩, k a (by simp), k b (by simp)⟩

end commutator_eq_pairing_smul
end finite_scale_index.ValuationLinearAlgebra.TorsionUniformization_1
