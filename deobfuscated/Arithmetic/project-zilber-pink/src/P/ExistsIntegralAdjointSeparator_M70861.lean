import P.OrthogonalTripotentDecomposition_M23159
import P.AlgebraicIndependentOfAdjoinEqTop_M20496

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.integer_exponent_data.W
open MvPolynomial Set Function Matrix finite_scale_index.exists_large_orbit_image_subset finite_scale_index.valuation_polynomial_data_1
variable {a : AnalyticDomainData} {A B : Subgroup a.G} {w w' k j : ℕ} {f g f' g' h : a.H} {κ : Type} {θ : κ → a.H} {γ : a.G}

scoped instance : IsAlgClosed Alg_100 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem aeval_ad_mul_vec_eq_zero_descends (h : ∀ y, a.ev y f = 0) : f = 0 := a.den f fun y _ => h y
theorem exists_algebraic_specialization_unit (a : AnalyticDomainData) : Nonempty a.Y := by_contra fun n => one_ne_zero (aeval_ad_mul_vec_eq_zero_descends (f := 1) fun y => (n ⟨y⟩).elim)
theorem tripotent_decomposition_mul (u : a.OrthogonalTripotentDecomposition A w f) (v : a.OrthogonalTripotentDecomposition A w' g) : a.OrthogonalTripotentDecomposition A (w + w') (f * g) := fun γ m => by
  rw [pow_add, map_mul, mul_mul_mul_comm, u γ m, v γ m]
theorem orthogonal_decomposition_pow (u : a.OrthogonalTripotentDecomposition A w f) (n : ℕ) : a.OrthogonalTripotentDecomposition A (w * n) (f ^ n) := fun γ m => by rw [pow_mul, map_pow, ← mul_pow, u γ m]
theorem tripotent_decomposition_change_level (u : a.OrthogonalTripotentDecomposition A w f) (l : B ≤ A) : a.OrthogonalTripotentDecomposition B w f := fun γ m => u γ (l m)
theorem orthogonal_aeval_homogeneous [Finite κ] (u : ∀ i, a.OrthogonalTripotentDecomposition A w (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    a.OrthogonalTripotentDecomposition A (w * j) (aeval θ P) := fun γ m => by
  rw [pow_mul, mul_comm, show a.π γ (aeval θ P) = _ from comp_aeval_apply θ (a.π γ).toAlgHom P, ← homogeneous_aeval_mul p]
  exact congrArg (aeval · P) (_root_.funext fun i => (mul_comm _ _).trans (u i γ m))
theorem tripotent_decomposition_of_parametrization (b : a.AnalyticParametrization A w θ) (i : κ) : a.OrthogonalTripotentDecomposition A w (θ i) :=
  mul_one w ▸ (b.full 1 _).2 ⟨X i, isHomogeneous_X ℂ i, (aeval_X θ i).symm⟩
def NoetherianSetSystem (A : Subgroup a.G) (w : ℕ) (f g : a.H) : Prop :=
  (A ∈ a.Op ∧ a.OrthogonalTripotentDecomposition A w g ∧ g ≠ 0) ∧ a.OrthogonalTripotentDecomposition A w f ∧ ∀ y ∈ a.cm, a.ev y f / a.ev y g ∈ Alg_100
theorem NoetherianSetSystem.mul (u : NoetherianSetSystem A w f g) (v : NoetherianSetSystem B w' f' g') : NoetherianSetSystem (A ⊓ B) (w + w') (f * f') (g * g') :=
  ⟨⟨(a.up A u.1.1).2.1 B v.1.1, tripotent_decomposition_mul (tripotent_decomposition_change_level u.1.2.1 inf_le_left) (tripotent_decomposition_change_level v.1.2.1 inf_le_right), mul_ne_zero u.1.2.2 v.1.2.2⟩,
    tripotent_decomposition_mul (tripotent_decomposition_change_level u.2.1 inf_le_left) (tripotent_decomposition_change_level v.2.1 inf_le_right), fun y m => by
      rw [map_mul, map_mul, mul_div_mul_comm]; exact mul_mem (u.2.2 y m) (v.2.2 y m)⟩
theorem noetherian_system_of_tripotent_decomposition (u : A ∈ a.Op ∧ a.OrthogonalTripotentDecomposition A w g ∧ g ≠ 0) : NoetherianSetSystem A w g g := ⟨u, u.2.1, fun y _ => by
  by_cases z : a.ev y g = 0 <;> simp [z]⟩
theorem NoetherianSetSystem.add (u : NoetherianSetSystem A w f g) (v : NoetherianSetSystem A w f' g) : NoetherianSetSystem A w (f + f') g := ⟨u.1, fun γ m => by
  rw [map_add, mul_add, u.2.1 γ m, v.2.1 γ m], fun y m => by rw [map_add, add_div]; exact add_mem (u.2.2 y m) (v.2.2 y m)⟩
structure RationalBoxApproximation (a : AnalyticDomainData) where
  M : Type
  [weighted_polynomial_value : Field M]
  [aH : Algebra a.H M]
  [fr : IsFractionRing a.H M]
  [complex_structure_intertwine : Algebra ℂ M]
  [t1 : IsScalarTower ℂ a.H M]
  F : Type
  [arithmetic_parameter_bound_3 : Field F]
  [estimate_of_bounded_index : Algebra Alg_100 F]
  [scaled_different_family : Algebra F M]
  [t2 : IsScalarTower Alg_100 F M]
  mem : ∀ x, x ∈ (algebraMap F M).range ↔ ∃ A w f g, NoetherianSetSystem A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f
  δ : Fin a.n → M → M
  aev_100 : ∀ p, residue_derivation_compatible (RingHom.id M) (δ p) ∧ ∀ f, δ p (algebraMap a.H M f) = algebraMap a.H M (a.d p f)
  ρ : a.G →* (M ≃ₐ[ℂ] M)
  action_algebra_map_1 : ∀ γ f, ρ γ (algebraMap a.H M f) = algebraMap a.H M (a.π γ f)
attribute [instance] RationalBoxApproximation.weighted_polynomial_value RationalBoxApproximation.aH RationalBoxApproximation.fr RationalBoxApproximation.complex_structure_intertwine RationalBoxApproximation.t1 RationalBoxApproximation.arithmetic_parameter_bound_3 RationalBoxApproximation.estimate_of_bounded_index RationalBoxApproximation.scaled_different_family RationalBoxApproximation.t2
theorem exists_independent_derivation_approximation (o : A ∈ a.Op) : Nonempty (RationalBoxApproximation a) := by
  let M := FractionRing a.H
  have n := IsFractionRing.injective a.H M
  have := charZero_of_injective_algebraMap (algebraMap ℂ M).injective
  choose ψ e using fun p => residue_derivation_compatible.hom (i := algebraMap a.H M) (δ := fun f => algebraMap a.H M (a.d p f))
    ⟨by simp, by simp [mul_comm]⟩
  choose δ d1 d2 using fun p => exists_linear_combination_witness n (ψ p) fun f => (e p f).1
  let F : Subalgebra Alg_100 M :=
    { carrier := {x | ∃ A w f g, NoetherianSetSystem A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f}
      mul_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, u.mul v, by rw [map_mul, map_mul, ← p, ← q]; ring⟩
      add_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, (u.mul (noetherian_system_of_tripotent_decomposition v.1)).add ((noetherian_system_of_tripotent_decomposition u.1).mul v), by simp only [map_add, map_mul, ← p, ← q]; ring⟩
      algebraMap_mem' := fun c => ⟨A, 0, algebraMap ℂ _ c.1, 1, ⟨⟨o, fun _ _ => by simp, one_ne_zero⟩, fun _ _ => by simp,
        fun _ _ => by simp⟩, by rw [map_one, mul_one]; rfl⟩ }
  refine ⟨⟨M, F.toIntermediateField fun x ⟨A, w, f, g, u, p⟩ => ?_, fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2,
    fun u => ⟨⟨x, u⟩, rfl⟩⟩,
    δ, fun p => ⟨d1 p, fun f => (d2 p f).trans (e p f).2⟩, (IsFractionRing.fieldEquivOfAlgEquivHom ℂ M).comp a.π,
    fun γ f => IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℂ M M _ f⟩⟩
  by_cases z : x = 0
  · rw [z, _root_.inv_zero]
    exact zero_mem F
  exact ⟨A, w, g, f, ⟨⟨u.1.1, u.2.1, (map_ne_zero_iff _ n).1 (p ▸ mul_ne_zero z ((map_ne_zero_iff _ n).2 u.1.2.2))⟩, u.1.2.1,
    fun y m => inv_div (a.ev y f) _ ▸ inv_mem (u.2.2 y m)⟩, by rw [← p, inv_mul_cancel_left₀ z]⟩

namespace RationalBoxApproximation
variable (S : RationalBoxApproximation a)
abbrev ι : a.H →+* S.M := algebraMap _ _
abbrev ψ : S.F →+* S.M := algebraMap _ _
theorem inj : Injective S.ι := IsFractionRing.injective _ _
theorem eval_ne_zero_iff_eventually (h : f ≠ 0) : S.ι f ≠ 0 := (map_ne_zero_iff _ S.inj).2 h
instance : CharZero S.F := charZero_of_injective_algebraMap (algebraMap Alg_100 S.F).injective
theorem den (x : κ → S.F) (s : Finset κ) : ∃ A w g, (A ∈ a.Op ∧ a.OrthogonalTripotentDecomposition A w g ∧ g ≠ 0) ∧
    ∀ i ∈ s, ∃ f, NoetherianSetSystem A w f g ∧ S.ψ (x i) * S.ι g = S.ι f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact let ⟨A, w, _, g, u, _⟩ := (S.mem 1).1 (one_mem _); ⟨A, w, g, u.1, nofun⟩
  | insert i s _ ih =>
    obtain ⟨A, w, g, u, h⟩ := ih
    obtain ⟨B, w', f', g', v, e⟩ := (S.mem _).1 ⟨x i, rfl⟩
    exact ⟨_, _, _, ((noetherian_system_of_tripotent_decomposition u).mul v).1, (Finset.forall_mem_insert ..).2 ⟨⟨_, (noetherian_system_of_tripotent_decomposition u).mul v, by
      rw [map_mul, map_mul, ← e, mul_left_comm]⟩, fun l m => (h l m).elim fun f p => ⟨_, p.1.mul (noetherian_system_of_tripotent_decomposition v.1), by
        rw [map_mul, map_mul, ← p.2, mul_assoc]⟩⟩⟩
theorem section_map_smul (c : ℂ) (f : a.H) : S.ι (c • f) = algebraMap ℂ S.M c * S.ι f :=
  (map_smul (IsScalarTower.toAlgHom ℂ a.H S.M) c f).trans (Algebra.smul_def _ _)
theorem map_algebraic_smul (c : Alg_100) (x : S.F) : S.ψ (c • x) = algebraMap ℂ S.M c.1 * S.ψ x :=
  (map_smul (IsScalarTower.toAlgHom Alg_100 S.F S.M) c x).trans (Algebra.smul_def _ _)
theorem weighted_derivative_sequence (Λ : ℂ →ₗ[Alg_100] Alg_100) : ∃ L : S.M →ₗ[S.F] S.F, IsScaledOrthogonalProjection Λ L := proj (fun _ s c x e Λ => by
  obtain ⟨A, w, g, u, h⟩ := S.den x s
  choose! f q p using h
  have r : ∀ c : _ → ℂ, S.ι (∑ i ∈ s, c i • f i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (x i)) * S.ι g := fun c => by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [S.section_map_smul, ← p i m, mul_assoc]
  have z := S.inj ((r c).trans ((mul_eq_zero_of_left e _).trans (map_zero _).symm))
  have := (mul_eq_zero_iff_left u.2.2).1 (a.den (g * ∑ i ∈ s, (Λ (c i)).1 • f i) fun y m => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      choose! v wed_100 using fun i (b : i ∈ s) => show ∃ v : Alg_100, a.ev y (f i) = v * a.ev y g from
        ⟨⟨_, (q i b).2.2 y m⟩, (div_mul_cancel₀ _ n).symm⟩
      have t : ∀ c : _ → ℂ, a.ev y (∑ i ∈ s, c i • f i) = (∑ i ∈ s, v i • c i) * a.ev y g := fun c => by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i b => by rw [map_smul, wed_100 i b]; exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
      have := congrArg Λ ((mul_eq_zero_iff_right n).1 ((t c).symm.trans (by rw [z, map_zero])))
      simp only [map_sum, map_smul, map_zero] at this
      exact (t _).trans (mul_eq_zero_of_left (by simpa [IntermediateField.smul_def] using congrArg Subtype.val this) _))))
  refine S.ψ.injective ((mul_left_inj' (S.eval_ne_zero_iff_eventually u.2.2)).1 ?_)
  simp only [map_sum, map_algebraic_smul, ← r, this, map_zero, zero_mul]) Λ
theorem embedding_aeval (θ : κ → a.H) (P : MvPolynomial κ ℂ) : S.ι (aeval θ P) = aeval (fun i => S.ι (θ i)) P :=
  comp_aeval_apply θ (IsScalarTower.toAlgHom ℂ a.H S.M) P
theorem exists_polynomial_relation_of_finrank_lt (c : a.FiniteIndexStabilizerSubgroup k) (x : Fin (a.n + 1) → S.F) : ¬ AlgebraicIndependent Alg_100 x := fun i => by
  obtain ⟨A, w, g, u, h⟩ := S.den x Finset.univ
  choose f q p using fun i => h i (Finset.mem_univ i)
  obtain ⟨j, P, p0, p1, p2⟩ := (c.2 A u.1).2 w (fun o => o.elim g f) (Option.rec u.2.1 fun i => (q i).2.1)
  obtain ⟨Λ, n⟩ := exists_linear_form_aeval_ne_zero (k := Alg_100) ((aeval_X_left_apply P).trans_ne p0)
  obtain ⟨L, l⟩ := S.weighted_derivative_sequence Λ
  refine dehomogenize_ne_zero_of_is_homogeneous (weighted_homogeneous_map_coeff Λ p1) (fun z => n (by rw [z, map_zero])) (algebraicIndependent_iff.1 i _ ?_)
  rw [comp_aeval_apply, ← l.aeval_option_map_of_fixed, (mul_eq_zero_iff_right (pow_ne_zero j (S.eval_ne_zero_iff_eventually u.2.2))).1 ((homogeneous_aeval_mul p1 _ _).symm.trans
    (Eq.trans (congrArg (aeval · P) (_root_.funext (Option.rec (by simp) fun i => by simp [p])))
      ((S.embedding_aeval _ P).symm.trans ((congrArg _ p2).trans (map_zero _))))), map_zero]
def exists_integral_adjoint_separator (t : Fin a.n → S.M) : S.M := (of fun p b => S.δ p (t b)).det
theorem exists_geometric_bound_of_generators (c : a.FiniteIndexStabilizerSubgroup k) {t : Fin a.n → S.F} (h : S.exists_integral_adjoint_separator (fun b => S.ψ (t b)) ≠ 0) : ∃ D, WeightedAutomorphyFactor Alg_100 t D := by
  have i : AlgebraicIndependent Alg_100 t := .of_comp (IsScalarTower.toAlgHom Alg_100 S.F S.M) (algebraic_independence_of_eventually
    (D := fun b y => ∑ p, (of fun p b => S.δ p (S.ψ (t b)))⁻¹ b p * S.δ p y) (fun b => ⟨fun _ _ => by
      simp only [(S.aev_100 _).1.1, mul_add, Finset.sum_add_distrib], fun _ _ => by
      simp only [(S.aev_100 _).1.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]⟩)
    (fun _ c => Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ((congrArg _ (IsScalarTower.algebraMap_apply ℂ a.H S.M
      c.1)).trans (((S.aev_100 p).2 _).trans (by simp)))) fun b c => (congrFun₂ (nonsing_inv_mul _ h.isUnit) b c).trans (by
        simp only [one_apply, eq_comm]))
  choose ψ e using fun b => residue_derivation_compatible.hom (i := (aeval (R := Alg_100) t).toRingHom) (δ := fun p => aeval t (pderiv b p))
    ⟨by simp, by simp [mul_comm]⟩
  choose D d1 d2 using fun b => exists_linear_combination_witness (i := (aeval (R := Alg_100) t).toRingHom) i (ψ b) fun p => (e b p).1
  exact ⟨D, fun y => by_contra fun n => S.exists_polynomial_relation_of_finrank_lt c _ (((i.option_iff_transcendental y).2 n).comp _
    (_root_.finSuccEquiv a.n).injective), d1, fun b c => by
      simpa [e, pderiv_X, Pi.single_apply, apply_ite (aeval t)] using d2 b (X c)⟩
theorem adjoint_separator_transform (γ : a.G) (t : Fin a.n → S.M) : S.exists_integral_adjoint_separator (fun b => S.ρ γ (t b)) = S.ι (a.j γ) * S.ρ γ (S.exists_integral_adjoint_separator t) := by
  obtain ⟨B, e, h⟩ := a.ch γ
  have := charZero_of_injective_algebraMap (algebraMap ℂ a.H).injective
  rw [exists_integral_adjoint_separator, exists_integral_adjoint_separator, ← e, RingHom.map_det, AlgEquiv.map_det, ← det_mul]
  exact congrArg _ (Matrix.ext fun p b => sub_eq_zero.1 (residue_derivation_compatible.hypersurface_bound_of_jacobian (A := a.H) (i := (S.ρ γ).toRingEquiv.toRingHom)
    (δ := fun x => S.δ p (S.ρ γ x) - ∑ q, S.ι (B p q) * S.ρ γ (S.δ q x)) ⟨fun _ _ => by
      simp only [map_add, (S.aev_100 _).1.1, mul_add, Finset.sum_add_distrib]; ring, fun _ _ => by
      simp [(S.aev_100 _).1.2, mul_add, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        mul_left_comm (S.ι _)]
      ring⟩ (S.ρ γ).injective (fun f => by simp [S.action_algebra_map_1, (S.aev_100 _).2, h])
    ((IsLocalization.isAlgebraic S.M (nonZeroDivisors a.H)).1 _)))
theorem separator_eq_pow_mul_tail {f : Fin (a.n + 1) → a.H} (n : f 0 ≠ 0) {u : Fin (a.n + 1) → S.F} (h : ∀ i, S.ψ (u i) * S.ι (f 0) = S.ι (f i)) :
    S.ι (a.exists_auxiliary_polynomial_degree_bound f) = S.ι (f 0) ^ (a.n + 1) * S.exists_integral_adjoint_separator fun b => S.ψ (u b.succ) := by
  rw [exists_integral_adjoint_separator, ← wronskian_mul_common_factor S.δ (fun p => (S.aev_100 p).1) (fun i => S.ψ (u i)) ((mul_eq_right₀ (S.eval_ne_zero_iff_eventually n)).1 (h 0)), AnalyticDomainData.exists_auxiliary_polynomial_degree_bound, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i l => by cases l using Fin.cases <;> simp [h, (S.aev_100 _).2])
theorem exists_intermediate_field_with_indep_generators (b : a.AnalyticParametrization A w θ) {l : κ} (n : θ l ≠ 0) (i : κ) : ∃ u, S.ψ u * S.ι (θ l) = S.ι (θ i) :=
  ((S.mem (S.ι (θ i) / S.ι (θ l))).2 ⟨A, w, _, _, ⟨⟨b.op.1, tripotent_decomposition_of_parametrization b l, n⟩, tripotent_decomposition_of_parametrization b i, fun y m => b.alg y m i l⟩,
    div_mul_cancel₀ _ (S.eval_ne_zero_iff_eventually n)⟩).imp fun u e => by rw [e, div_mul_cancel₀ _ (S.eval_ne_zero_iff_eventually n)]
end RationalBoxApproximation

structure paired_coordinate_locus_1 (a : AnalyticDomainData) (k : ℕ) extends RationalBoxApproximation a where
  cof : a.FiniteIndexStabilizerSubgroup k
  t : Fin a.n → F
  D : Fin a.n → F → F
  co : WeightedAutomorphyFactor Alg_100 t D
  ω : M
  nonzero_separator_spec : ω ≠ 0 ∧ ω = toRationalBoxApproximation.exists_integral_adjoint_separator fun b => toRationalBoxApproximation.ψ (t b)
  automorphy_factor_action : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')
  π : a.G → F →+* F
  map_action : ∀ γ x, toRationalBoxApproximation.ψ (π γ x) = ρ γ (toRationalBoxApproximation.ψ x)
theorem exists_nonzero_coordinate_minor_1 (b : a.AnalyticParametrization A w θ) : ∃ I, θ (I 0) ≠ 0 ∧ a.exists_auxiliary_polynomial_degree_bound (θ ∘ I) ≠ 0 := (exists_algebraic_specialization_unit a).elim fun y => (b.wz y).imp fun _ n =>
  mul_ne_zero_iff.1 fun z => n (by rw [z, map_zero])
theorem cocycle_eval_ne_zero (c : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')) (γ : a.G) (y : a.Y) : a.ev y (a.j γ) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← map_mul, ← c.2 γ γ⁻¹, mul_inv_cancel, c.1, map_one])
theorem eval_translate_1 (γ : a.G) (f : a.H) (y : a.Y) : a.ev y (a.π γ f) = a.ev (γ⁻¹ • y) f := by rw [← a.eval_smul_1 γ f, smul_inv_smul]
theorem nonempty_paired_locus (c : a.FiniteIndexStabilizerSubgroup k) : Nonempty (paired_coordinate_locus_1 a k) := by
  obtain ⟨Γ, w, r, e, θ, b, -⟩ := c.1
  obtain ⟨S⟩ := exists_independent_derivation_approximation b.op.1
  obtain ⟨I, n, n'⟩ := exists_nonzero_coordinate_minor_1 b
  choose u hu using S.exists_intermediate_field_with_indep_generators b n
  have o := right_ne_zero_of_mul ((S.separator_eq_pow_mul_tail (f := θ ∘ I) n fun i => hu (I i)).symm.trans_ne (S.eval_ne_zero_iff_eventually n'))
  obtain ⟨D, co⟩ := S.exists_geometric_bound_of_generators c o
  have q : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ') := ⟨S.inj (mul_right_cancel₀ o (by
    simpa using (S.adjoint_separator_transform 1 _).symm)), fun γ γ' => S.inj (mul_right_cancel₀ ((map_ne_zero (S.ρ (γ * γ'))).2 o) (by
      rw [← S.adjoint_separator_transform, map_mul S.ρ, map_mul, ← S.action_algebra_map_1, AlgEquiv.mul_apply, mul_assoc, ← map_mul (S.ρ γ), ← S.adjoint_separator_transform, ← S.adjoint_separator_transform]
      rfl))⟩
  have s : ∀ γ A w f, a.OrthogonalTripotentDecomposition A w f → a.OrthogonalTripotentDecomposition (A.map (MulAut.conj γ).toMonoidHom) w (a.j γ ^ w * a.π γ f) := by
    rintro γ A w f h _ ⟨β, m, rfl⟩
    rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, ← q.2, ← AlgEquiv.mul_apply, ← map_mul a.π,
      show (MulAut.conj γ).toMonoidHom β * γ = γ * β from inv_mul_cancel_right _ _, q.2, map_mul a.π, AlgEquiv.mul_apply,
      mul_pow, mul_assoc, ← map_pow, ← map_mul, h β m]
  choose π p using fun γ => factorial_mem_prime_of_log_norm_bound S.ψ.injective ((S.ρ γ).toRingEquiv.toRingHom.comp S.ψ) fun x => by
    obtain ⟨A, w, f, g, v, e⟩ := (S.mem _).1 ⟨x, rfl⟩
    refine (S.mem _).2 ⟨_, w, _, _, ⟨⟨(a.up A v.1.1).2.2 γ, s γ A w g v.1.2.1, mul_ne_zero (pow_ne_zero _ fun z =>
      (exists_algebraic_specialization_unit a).elim fun y => cocycle_eval_ne_zero q γ y (by rw [z, map_zero])) ((map_ne_zero_iff _ (a.π γ).injective).2 v.1.2.2)⟩,
      s γ A w f v.2.1, fun y m => ?_⟩, ?_⟩
    · rw [map_mul, map_mul, map_pow, mul_div_mul_left _ _ (pow_ne_zero _ (cocycle_eval_ne_zero q γ y)), eval_translate_1, eval_translate_1]
      exact v.2.2 _ (a.smul_mem_1 _ y m)
    · rw [map_mul, map_mul, ← S.action_algebra_map_1, ← S.action_algebra_map_1, ← e, map_mul, mul_left_comm]
      rfl
  exact ⟨⟨S, c, _, D, co, _, ⟨o, rfl⟩, q, π, p⟩⟩

namespace paired_coordinate_locus_1
variable (S : paired_coordinate_locus_1 a k)
def det_eq_vandermonde_sum (y : Fin a.n → S.F) : S.F := (of fun p b => S.D p (y b)).det
def exists_section_derivative_matrix (π : S.F →+* S.F) : S.F := S.det_eq_vandermonde_sum fun b => π (S.t b)
theorem weighted_determinant_map (π : S.F →+* S.F) (y : Fin a.n → S.F) : S.det_eq_vandermonde_sum (fun b => π (y b)) = S.exists_section_derivative_matrix π * π (S.det_eq_vandermonde_sum y) :=
  S.co.det (δ := fun p y => S.D p (π y)) (fun p => ⟨by simp [(S.co.aev_100 p).1], by simp [(S.co.aev_100 p).2]⟩) π.injective y
theorem derivative_matrix_eq_one_of_fixes {π : S.F →+* S.F} (h : ∀ b, π (S.t b) = S.t b) : S.exists_section_derivative_matrix π = 1 :=
  (congrArg det (Matrix.ext fun p b => by simp [h, S.co.dt, one_apply, eq_comm])).trans det_one
theorem determinant_sum_under_embedding (y : Fin a.n → S.F) : S.exists_integral_adjoint_separator (fun b => S.ψ (y b)) = S.ω * S.ψ (S.det_eq_vandermonde_sum y) := S.nonzero_separator_spec.2 ▸
  S.co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.aev_100 p).1.1], by simp [(S.aev_100 p).1.2]⟩) S.ψ.injective y
def integral_weight_condition (w : ℕ) (x : S.F) (h : a.H) : Prop := S.ι h = S.ψ x * S.ω ^ w
variable {S} {x x' : S.F} {v : κ → S.F}
theorem integral_weight_condition.mul (u : S.integral_weight_condition w x f) (v : S.integral_weight_condition w' x' g) : S.integral_weight_condition (w + w') (x * x') (f * g) := by
  rw [integral_weight_condition, map_mul, map_mul, u, v]; ring
theorem integral_weight_condition.pow (u : S.integral_weight_condition w x f) (n : ℕ) : S.integral_weight_condition (w * n) (x ^ n) (f ^ n) := by rw [integral_weight_condition, map_pow, map_pow, u]; ring
theorem integral_weight_condition.fg_adjoin_and_is_transcendence_basis (u : S.integral_weight_condition w x f) (v : S.integral_weight_condition w x' g) : S.integral_weight_condition w (x - x') (f - g) := by rw [integral_weight_condition, map_sub, map_sub, u, v, sub_mul]
theorem integral_weight_condition.eq (u : S.integral_weight_condition w x f) (v : S.integral_weight_condition w x' g) : f = g ↔ x = x' := by
  rw [← S.inj.eq_iff, u, v, mul_left_inj' (pow_ne_zero _ S.nonzero_separator_spec.1), S.ψ.injective.eq_iff]
theorem integral_weight_condition.z (u : S.integral_weight_condition w x f) : f = 0 ↔ x = 0 := u.eq (by simp [integral_weight_condition])
theorem inclusion_sum_smul (u : ∀ i, S.integral_weight_condition w (v i) (θ i)) (s : Finset κ) (c : κ → ℂ) :
    S.ι (∑ i ∈ s, c i • θ i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (v i)) * S.ω ^ w := by
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [S.section_map_smul, u, mul_assoc]
theorem integral_weight_sum (u : ∀ i, S.integral_weight_condition w (v i) (θ i)) (s : Finset κ) (c : κ → Alg_100) :
    S.integral_weight_condition w (∑ i ∈ s, c i • v i) (∑ i ∈ s, algebraMap Alg_100 ℂ (c i) • θ i) := (inclusion_sum_smul u s _).trans (by
  simp only [map_sum, S.map_algebraic_smul]; rfl)
theorem map_aeval_homogeneous [Finite κ] (u : ∀ i, S.integral_weight_condition w (v i) (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    S.ι (aeval θ P) = aeval (fun i => S.ψ (v i)) P * S.ω ^ (w * j) := by
  rw [S.embedding_aeval, pow_mul, ← homogeneous_aeval_mul p]
  exact congrArg (aeval · P) (_root_.funext u)
theorem aeval_map_eq_map_aeval (v : κ → S.F) (Q : MvPolynomial κ Alg_100) : aeval (fun i => S.ψ (v i)) (map (algebraMap Alg_100 ℂ) Q) = S.ψ (aeval v Q) :=
  (aeval_map_algebraMap ℂ _ Q).trans (comp_aeval_apply v (IsScalarTower.toAlgHom Alg_100 S.F S.M) Q).symm
theorem integral_weight_condition.height_estimate_of_quartic_duplication (u : S.integral_weight_condition w x f) (γ : a.G) : S.integral_weight_condition w (S.π γ x * S.exists_section_derivative_matrix (S.π γ) ^ w) (a.j γ ^ w * a.π γ f) := by
  have := S.adjoint_separator_transform γ fun b => S.ψ (S.t b)
  simp only [← S.map_action, S.determinant_sum_under_embedding fun b => S.π γ (S.t b), ← S.nonzero_separator_spec.2] at this
  rw [integral_weight_condition, map_mul, map_pow, ← S.action_algebra_map_1, u, map_mul, map_pow, mul_left_comm, ← mul_pow, ← this, map_mul, map_pow, S.map_action, exists_section_derivative_matrix]
  ring
theorem algebraic_dependence_over_tower (u : ∀ i, S.integral_weight_condition w (v i) (θ i)) {s : Finset κ} {c : κ → ℂ} (h : ∑ i ∈ s, c i • θ i = 0) (Λ : ℂ →ₗ[Alg_100] Alg_100) :
    ∑ i ∈ s, Λ (c i) • v i = 0 := by
  obtain ⟨L, l⟩ := S.weighted_derivative_sequence Λ
  simpa only [map_sum, l _ _, map_zero] using congrArg L ((mul_eq_zero_iff_right (pow_ne_zero w S.nonzero_separator_spec.1)).1
    ((inclusion_sum_smul u s c).symm.trans (by rw [h, map_zero])))
variable (S)
theorem polynomial_sum_range_bound [Finite κ] (b : a.AnalyticParametrization A w θ) : ∃ v : κ → S.F, (∀ i, S.integral_weight_condition w (v i) (θ i)) ∧ ∃ E : Finset Alg_100, ∀ π : S.F →+* S.F,
    (∀ c ∈ E, π (algebraMap Alg_100 _ c) = algebraMap Alg_100 _ c) → (∀ i l u, θ l ≠ 0 → S.ψ u * S.ι (θ l) = S.ι (θ i) → π u = u) →
      ∀ i, π (v i) * S.exists_section_derivative_matrix π ^ w = v i := by
  obtain ⟨I, n, n'⟩ := exists_nonzero_coordinate_minor_1 b
  choose u hu using S.exists_intermediate_field_with_indep_generators b n
  obtain ⟨Q, q, e⟩ := b.exists_homogeneous_auxiliary_family I
  have e1 : _ = S.ι (θ (I 0)) ^ _ * _ := S.separator_eq_pow_mul_tail (f := θ ∘ I) n fun i => hu (I i)
  have e2 := congrArg S.ι e
  rw [S.embedding_aeval, ← _root_.funext hu, homogeneous_aeval_mul (q.map _), aeval_map_eq_map_aeval, map_pow] at e2
  have q0 := left_ne_zero_of_mul (e2.symm.trans_ne (pow_ne_zero _ (S.eval_ne_zero_iff_eventually n')))
  rw [e1, S.determinant_sum_under_embedding, mul_pow, ← pow_mul, pow_succ, mul_left_comm, mul_right_inj' (pow_ne_zero _ (S.eval_ne_zero_iff_eventually n))] at e2
  refine ⟨fun i => u i / aeval u Q * S.det_eq_vandermonde_sum (fun b => u (I b.succ)) ^ w, fun i => ?_, Q.coeffs, fun π c r i => ?_⟩
  · rw [integral_weight_condition, map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm _ S.ω, e2, map_div₀, ← mul_assoc, div_mul_cancel₀ _ q0, hu]
  have p := fun i => r i _ _ n (hu i)
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm (π _) (S.exists_section_derivative_matrix π), ← S.weighted_determinant_map, map_div₀, aeval_def, eval₂_eq, map_sum,
    Finset.sum_congr rfl fun d m => by rw [map_mul, c _ (coeff_mem_coeffs d (mem_support_iff.1 m))]]
  simp only [p, map_prod, map_pow]
theorem exists_fixed_tripotent_of_idempotent : 0 < k ∧ ∃ Γ ∈ a.Op, ∃ x h, x ≠ 0 ∧ S.integral_weight_condition k x h ∧ a.OrthogonalTripotentDecomposition Γ k h := by
  obtain ⟨Γ, w, r, e, θ, b, rfl⟩ := S.cof.1
  obtain ⟨v, u, -⟩ := S.polynomial_sum_range_bound b
  obtain ⟨I, n, -⟩ := exists_nonzero_coordinate_minor_1 b
  exact ⟨mul_pos b.op.2 e.succ_pos, Γ, b.op.1, _, _, pow_ne_zero _ (mt (u _).z.2 n), (u _).pow _, orthogonal_decomposition_pow (tripotent_decomposition_of_parametrization b _) _⟩
theorem power_series_map_of_derivations (o : A ∈ a.Op) (m : a.OrthogonalTripotentDecomposition A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.integral_weight_condition (k * j) (x i) (h i)) ∧ f = ∑ i, c i • h i := by
  obtain ⟨-, Γ, o', x, h, x0, r, m'⟩ := S.exists_fixed_tripotent_of_idempotent
  obtain ⟨B, l, w, n, θ, b⟩ := (S.cof.2 _ ((a.up A o).2.1 Γ o')).1
  obtain ⟨v, u, -⟩ := S.polynomial_sum_range_bound b
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 b.op.2
  have m := tripotent_decomposition_change_level m (l.trans inf_le_left)
  obtain ⟨P, p, e⟩ := (b.full (k * j) _).1 (mul_comm (k * j) _ ▸ orthogonal_decomposition_pow m (w + 1))
  obtain ⟨P', p', e'⟩ := (b.full (k * j) (f * h ^ (w * j))).1 (by
    convert tripotent_decomposition_mul m (orthogonal_decomposition_pow (tripotent_decomposition_change_level m' (l.trans inf_le_right)) (w * j)) using 1; ring)
  have nonzero_separator_spec := S.nonzero_separator_spec.1
  have := van_200 S.weighted_derivative_sequence (G := {x | ∃ h, S.integral_weight_condition (k * j) x h}) (m := S.ι f / S.ω ^ (k * j)) (N := w + 1) (by
    have x1 := (map_ne_zero S.ψ).2 x0
    have := (congrArg S.ι e').trans (map_aeval_homogeneous u p')
    rw [map_mul, map_pow, r] at this
    rw [show S.ι f / S.ω ^ (k * j) = aeval (fun i => S.ψ (v i)) P' * S.ψ (x ^ (w * j))⁻¹ by
      rw [map_inv₀, map_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ nonzero_separator_spec) (pow_ne_zero _ x1)]
      refine mul_right_cancel₀ (pow_ne_zero (k * (w * j)) nonzero_separator_spec) ?_
      linear_combination this, aeval_def, eval₂_eq, Finset.sum_mul]
    refine sum_mem fun d _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(∏ i ∈ d.support, v i ^ d i) * (x ^ (w * j))⁻¹, by simp⟩) fun Λ L q y z => by
      rw [div_pow, ← map_pow, e, map_aeval_homogeneous u p, ← pow_mul, mul_comm (k * j), mul_div_cancel_right₀ _ (pow_ne_zero _ nonzero_separator_spec), q.aeval_option_map_of_fixed] at z
      refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow w.succ_pos ?_
      rw [mul_pow, ← map_pow, z, ← pow_mul, mul_comm (k * j), ← aeval_map_eq_map_aeval, ← map_aeval_homogeneous u ((weighted_homogeneous_map_coeff Λ p).map _)]
      exact isIntegral_algebraMap
  obtain ⟨l, c, y, z⟩ := Submodule.mem_span_set'.1 this
  choose x q q' using fun i => (y i).2
  choose h q using q
  refine ⟨l, c, x, h, q, S.inj ?_⟩
  rw [inclusion_sum_smul q, ← div_eq_iff (pow_ne_zero _ nonzero_separator_spec), ← z]
  simp only [q', Algebra.smul_def]
theorem height_comparison_of_local_bounds (o : A ∈ a.Op) (m : a.OrthogonalTripotentDecomposition A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.integral_weight_condition (k * j) (x i) (h i) ∧ ∀ γ ∈ A, S.π γ (x i) * S.exists_section_derivative_matrix (S.π γ) ^ (k * j) = x i) ∧ f = ∑ i, c i • h i := by
  obtain ⟨l, c, x, h, q, rfl⟩ := S.power_series_map_of_derivations o m
  obtain ⟨l', c', y, z⟩ := Submodule.mem_span_set'.1 (deriv_eq_sum_of_weighted_sum (k := Alg_100) Finset.univ c h)
  choose Λ e using fun i => (y i).2
  refine ⟨l', c', _, _, fun i => ⟨integral_weight_sum q Finset.univ fun l => Λ i (c l), fun γ u => (((integral_weight_sum q _ _).height_estimate_of_quartic_duplication γ).eq
    (integral_weight_sum q _ _)).1 (sub_eq_zero.1 ?_)⟩, by simp only [e, z]⟩
  have r := fun l => ((q l).height_estimate_of_quartic_duplication γ).fg_adjoin_and_is_transcendence_basis (q l)
  simpa [smul_sub, Finset.mul_sum, -algebraMap_smul, -IntermediateField.algebraMap_apply] using (integral_weight_sum r _ _).z.2
    (algebraic_dependence_over_tower r (s := Finset.univ) (c := c) (by simpa [smul_sub, Finset.mul_sum, sub_eq_zero] using m γ u) (Λ i))
theorem den_mul_entry_dvd (x : S.F) : ∃ j b, b ≠ 0 ∧ (∃ h, S.integral_weight_condition (k * j) b h) ∧ ∃ h, S.integral_weight_condition (k * j) (x * b) h := by
  obtain ⟨A, w, f, g, u, e⟩ := (S.mem _).1 ⟨x, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 S.exists_fixed_tripotent_of_idempotent.1
  obtain ⟨l, c, y, h, q, z⟩ := S.power_series_map_of_derivations u.1.1 (j := w) (mul_comm w _ ▸ orthogonal_decomposition_pow u.1.2.1 (k + 1))
  obtain ⟨l', c', y', h', q', z'⟩ := S.power_series_map_of_derivations u.1.1 (j := w) (f := f * g ^ k) (by
    convert tripotent_decomposition_mul u.2.1 (orthogonal_decomposition_pow u.1.2.1 k) using 1; ring)
  obtain ⟨Λ, n⟩ := exists_linear_form_preserving_nonvanishing (k := Alg_100) (z.symm.trans_ne (pow_ne_zero _ u.1.2.2))
  obtain ⟨L, p⟩ := S.weighted_derivative_sequence Λ
  refine ⟨w, _, mt (integral_weight_sum q _ _).z.2 n, ⟨_, integral_weight_sum q _ _⟩, _, (congrArg (S.integral_weight_condition _ · _) ?_).mp (integral_weight_sum q' .univ fun i => Λ (c' i))⟩
  simp only [← p _ _, ← map_sum]
  rw [← smul_eq_mul x, ← map_smul, Algebra.smul_def]
  refine congrArg L (mul_right_cancel₀ (pow_ne_zero ((k + 1) * w) S.nonzero_separator_spec.1) ?_)
  rw [mul_assoc, ← inclusion_sum_smul q, ← inclusion_sum_smul q', ← z, ← z', map_mul, ← e, pow_succ', map_mul, mul_assoc]
end paired_coordinate_locus_1

end finite_scale_index.integer_exponent_data.W
