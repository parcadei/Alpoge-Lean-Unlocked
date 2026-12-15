import P.ExistsRightInverseMinorBound_M65089
import P.ExistsRescaledParameterBounds_M69084

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.A
open MvPolynomial Matrix W W.IntegralPolynomials_2

theorem exists_complex_extension_of_integral {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] (f : R →+* S) (hf : f.IsIntegral) (χ : R →+* ℂ)
    (group_action_of_lie_data : Function.Injective f) (h_arg_5572 : Function.Injective χ) : ∃ χ' : S →+* ℂ, ∀ x, χ' (f x) = χ x := by
  let _ := f.toAlgebra
  let _ := χ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 h_arg_5572
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).2 group_action_of_lie_data
  let ψ : S →ₐ[R] ℂ := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, ψ.commutes⟩
theorem lo {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.IsIntegral) (χ : R →+* ℂ)
    (h : ∀ x, f x = 0 → χ x = 0) : ∃ χ' : S →+* ℂ, ∀ x, χ' (f x) = χ x := by
  obtain ⟨Q, hQ, e⟩ : ∃ Q : Ideal S, Q.IsPrime ∧ Q.comap f = RingHom.ker χ := by
    let _ := f.toAlgebra
    have : Algebra.IsIntegral R S := ⟨hf⟩
    have := RingHom.ker_isPrime χ
    obtain ⟨Q, -, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker χ) (⊥ : Ideal S) fun x hx => h x hx
    exact ⟨Q, hQ⟩
  obtain ⟨ψ, hψ⟩ := exists_complex_extension_of_integral (Ideal.quotientMap Q f le_rfl) (hf.quotient f) (Ideal.Quotient.lift _ χ fun x hx => e.le hx)
    Ideal.quotientMap_injective (RingHom.lift_injective_of_ker_le_ideal _ _ e.ge)
  exact ⟨ψ.comp (Ideal.Quotient.mk Q), fun x => hψ (Ideal.Quotient.mk _ x)⟩
theorem algebraic_independent_of_generation {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] [IsDomain 𝔄] {τ : Type} [Fintype τ] (s γ : τ → 𝔄) (hγ : AlgebraicIndependent ℂ γ)
    (h : ∀ T : Subalgebra ℂ 𝔄, SubspaceDivisorData T → (∀ j, s j ∈ T) → ∀ x, x ∈ T) (α : 𝔄) : AlgebraicIndependent ℂ s ∧
      ∃ H : MvPolynomial (Option τ) ℂ, (optionEquivLeft ℂ τ H).Monic ∧ 0 < (optionEquivLeft ℂ τ H).natDegree ∧
        ∀ F, aeval (fun o : Option τ => o.elim α s) F = 0 ↔ H ∣ F := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range s)) 𝔄 :=
    ⟨fun x => (integral_of_subalgebra_generators s h _ (fun j => ⟨⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, rfl⟩) x).isAlgebraic⟩
  have hs := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ s hγ.cardinalMk_le_trdeg).1
  let _ := (aeval s : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) 𝔄 := IsScalarTower.of_algebraMap_eq fun r => ((aeval s).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) 𝔄 := (faithfulSMul_iff_algebraMap_injective _ _).2 hs
  have hα := integral_of_subalgebra_generators s h (MvPolynomial τ ℂ) (fun j => ⟨X j, aeval_X s j⟩) α
  obtain ⟨H, hH⟩ := (optionEquivLeft ℂ τ).surjective (minpoly (MvPolynomial τ ℂ) α)
  refine ⟨hs, H, hH ▸ minpoly.monic hα, hH ▸ minpoly.natDegree_pos hα, fun F => ?_⟩
  rw [← map_dvd_iff (optionEquivLeft ℂ τ), hH, ← minpoly.isIntegrallyClosed_dvd_iff hα, ← opt]
  rfl
theorem exists_alg_hom_of_relations {𝔄 τ : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] (g : τ → 𝔄) (h : ∀ T : Subalgebra ℂ 𝔄, SubspaceDivisorData T → (∀ o, g o ∈ T) → ∀ x, x ∈ T)
    (p : τ → ℂ) (hp : ∀ F : MvPolynomial τ ℂ, aeval g F = 0 → eval p F = 0) : ∃ χ : 𝔄 →ₐ[ℂ] ℂ, ∀ o, χ (g o) = p o := by
  let _ := (aeval g : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) 𝔄 := IsScalarTower.of_algebraMap_eq fun r => ((aeval g).commutes r).symm
  obtain ⟨χ, hχ⟩ := lo (aeval g : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom
    (integral_of_subalgebra_generators g h (MvPolynomial τ ℂ) fun o => ⟨X o, aeval_X g o⟩) (eval p) hp
  exact ⟨⟨χ, fun r => by simpa using hχ (C r)⟩, fun o => by simpa using hχ (X o)⟩

theorem closure_inverse_power_eq {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] {T : Subalgebra ℂ 𝔄} (hT : SubspaceDivisorData T) {n : ℕ} (n0 : 0 < n) {x : 𝔄} (h : x ^ n ∈ T) :
    x ∈ T := by
  exact hT _ (IsIntegral.of_pow n0 (isIntegral_algebraMap (x := (⟨_, h⟩ : T))))
theorem aeval_vanishes_of_map_eq_zero {R 𝔄 τ : Type} [CommRing R] [Algebra ℂ R] [CommRing 𝔄] [Algebra ℂ 𝔄] (φ : R →ₐ[ℂ] 𝔄) {f : R} {g : τ → R}
    {F : MvPolynomial (Option τ) ℂ} (h : φ (aeval (fun o : Option τ => o.elim f g) F) = 0) :
    aeval (fun o : Option τ => o.elim (φ f) fun j => φ (g j)) F = 0 := by
  rw [← h, comp_aeval_apply]
  exact congrArg (fun x => aeval x F) (funext fun o => by cases o <;> rfl)
theorem exists_uniform_representation_parameters {𝔄 π : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] [IsDomain 𝔄] [Fintype π] (T : Subalgebra ℂ 𝔄) (hT : SubspaceDivisorData T)
    (V : Submodule ℂ 𝔄) (fg : V.FG) (h0 : ∃ v ∈ V, v ≠ 0) (g : π → 𝔄) (hg : ∀ p, g p ∈ T) (x : 𝔄)
    (h : ∀ v ∈ V, ∃ a : π → 𝔄, (∀ p, a p ∈ V) ∧ v * x = ∑ p, a p * g p) : x ∈ T := by
  obtain ⟨v, v1, v0⟩ := h0
  refine hT _ (isIntegral_of_smul_mem_submodule (Submodule.span T (V : Set 𝔄)) (fun h0 => v0 (Submodule.span_eq_bot.1 h0 _ v1))
    fg.span _ fun y hy => ?_)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, a1, a2⟩ := h y hy
    rw [smul_eq_mul, mul_comm, a2]
    refine sum_mem fun p _ => ?_
    rw [mul_comm]
    exact Submodule.smul_mem _ (⟨_, hg p⟩ : T) (Submodule.subset_span (a1 p))
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul t x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

theorem exists_nonzero_balancing_minor {Y Q : Type} (a : Y → Q → ℂ) (b : ℕ) (hb : ∀ r (J : Fin r → Q), LinearIndependent ℂ (fun i y => a y (J i)) → r ≤ b) :
    ∃ r ≤ b, ∃ I : Fin r → Y, (∃ J, IntegralLinearIndependence.exi_136 a I J ≠ 0) ∧ ∀ J, IntegralLinearIndependence.exi_136 a I J ≠ 0 → ∀ q, ∃ c : Fin r → ℂ, ∀ y,
      a y q = ∑ i, c i * a y (J i) := by
  classical
  have le : ∀ r (I : Fin r → Y) J, IntegralLinearIndependence.exi_136 a I J ≠ 0 → r ≤ b := fun r I J h => hb r J
    (LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ I) (Matrix.linearIndependent_cols_of_det_ne_zero h))
  have h0 : ∃ (I : Fin 0 → Y) (J : Fin 0 → Q), IntegralLinearIndependence.exi_136 a I J ≠ 0 := ⟨Fin.elim0, Fin.elim0, by simp [IntegralLinearIndependence.exi_136]⟩
  obtain ⟨r, r1, ⟨I, h1⟩, h2⟩ : ∃ r ≤ b, (∃ (I : Fin r → Y) (J : Fin r → Q), IntegralLinearIndependence.exi_136 a I J ≠ 0) ∧
      (r + 1 ≤ b → ¬∃ (I : Fin (r + 1) → Y) (J : Fin (r + 1) → Q), IntegralLinearIndependence.exi_136 a I J ≠ 0) := ⟨_, Nat.findGreatest_le b,
    Nat.findGreatest_spec (P := fun r => ∃ (I : Fin r → Y) (J : Fin r → Q), IntegralLinearIndependence.exi_136 a I J ≠ 0) b.zero_le h0,
    Nat.findGreatest_is_greatest (P := fun r => ∃ (I : Fin r → Y) (J : Fin r → Q), IntegralLinearIndependence.exi_136 a I J ≠ 0) (Nat.lt_succ_self _)⟩
  refine ⟨r, r1, I, h1, fun J blo_104 q => ?_⟩
  refine ⟨fun i => -((-1) ^ (i.succ : ℕ) * IntegralLinearIndependence.exi_136 a I (Fin.cons q J ∘ i.succ.succAbove)) / IntegralLinearIndependence.exi_136 a I J, fun y => ?_⟩
  have h3 : IntegralLinearIndependence.exi_136 a (Fin.cons y I) (Fin.cons q J) = 0 := by_contra fun h => h2 (le _ _ _ h) ⟨_, _, h⟩
  rw [IntegralLinearIndependence.exi_136, det_succ_row_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul] at h3
  have h4 : a y q * IntegralLinearIndependence.exi_136 a I J + ∑ i : Fin r, (-1) ^ (i.succ : ℕ) * a y (J i) * IntegralLinearIndependence.exi_136 a I (Fin.cons q J ∘ i.succ.succAbove) = 0 := h3
  rw [(eq_div_iff blo_104).2 (eq_neg_of_add_eq_zero_left h4), ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {A σ : Type} (Y : Set A) (w : σ → ℕ) (u : A → σ → ℂ)
def PeriodGrowthBounds : Set (σ → ℂ) := {v | ∃ y ∈ Y, ∃ l : ℂ, v = fun o => l ^ w o * u y o}
def hypersurface_coefficient_family : Set (σ → ℂ) := {v | ∀ P, (∀ x ∈ PeriodGrowthBounds Y w u, eval x P = 0) → eval v P = 0}
def BoundedProductRing : Type := (con_100 Y w u).range
instance : CommRing (BoundedProductRing Y w u) := inferInstanceAs (CommRing (con_100 Y w u).range)
instance : Algebra ℂ (BoundedProductRing Y w u) := inferInstanceAs (Algebra ℂ (con_100 Y w u).range)
def bilinear_indexed_matrix : MvPolynomial σ ℂ →ₐ[ℂ] BoundedProductRing Y w u := (con_100 Y w u).rangeRestrict
variable {Y w u}
theorem eval_germ_of_proportional_coordinates {P : MvPolynomial σ ℂ} : bilinear_indexed_matrix Y w u P = 0 ↔ con_100 Y w u P = 0 := by
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
theorem bilinear_matrix_surjective : Function.Surjective (bilinear_indexed_matrix Y w u) := by
  exact (con_100 Y w u).rangeRestrict_surjective
theorem bounded_product_ring_is_domain (h : root_algebra_compatibility Y w u) (hY : Y.Nonempty) : IsDomain (BoundedProductRing Y w u) := by
  exact IntegralPolynomials_2.prime_quotient_substitution_relations h hY
attribute [irreducible] bilinear_indexed_matrix BoundedProductRing
theorem cayley_transform_eq_iff {P : MvPolynomial σ ℂ} : bilinear_indexed_matrix Y w u P = 0 ↔ ∀ x ∈ PeriodGrowthBounds Y w u, eval x P = 0 := by
  have h : ∀ (y : Y) l, (con_100 Y w u P y).eval l = eval (fun o => l ^ w o * u y o) P := fun y l => by
    induction P using MvPolynomial.induction_on with
    | C r => simp [con_100]
    | add p q hp hq => simp only [map_add, Pi.add_apply, Polynomial.eval_add, hp, hq]
    | mul_X p o hp => rw [map_mul, map_mul, Pi.mul_apply, Polynomial.eval_mul, hp, con_100, aeval_X, eval_X,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨fun h0 => ?_, fun h0 => eval_germ_of_proportional_coordinates.2 (funext fun y => Polynomial.funext fun l => (h y l).trans
    ((h0 _ ⟨y, y.2, l, rfl⟩).trans Polynomial.eval_zero.symm))⟩
  rintro _ ⟨y, hy, l, rfl⟩
  rw [← h ⟨y, hy⟩, eval_germ_of_proportional_coordinates.1 h0]
  exact Polynomial.eval_zero
theorem weighted_matrix_eq_zero_iff {P : MvPolynomial σ ℂ} {j : ℕ} (h : IsWeightedHomogeneous w P j) : bilinear_indexed_matrix Y w u P = 0 ↔ ∀ y ∈ Y, eval (u y) P = 0 := by
  refine cayley_transform_eq_iff.trans ⟨fun h0 y hy => h0 _ ⟨y, hy, 1, by simp⟩, ?_⟩
  rintro h0 _ ⟨y, hy, l, rfl⟩
  exact (IntegralCoordinates_3.eval_weighted_homogeneous_scale (RingHom.id ℂ) h l _).trans (mul_eq_zero_of_right _ (h0 y hy))
theorem eval_eq_zero_of_mem_hypersurface {P : MvPolynomial σ ℂ} {j : ℕ} (h : IsWeightedHomogeneous w P j) (h0 : ∀ y ∈ Y, eval (u y) P = 0) {v : σ → ℂ}
    (wed_100 : v ∈ hypersurface_coefficient_family Y w u) : eval v P = 0 := by
  exact wed_100 P (cayley_transform_eq_iff.1 ((weighted_matrix_eq_zero_iff h).2 h0))
theorem ev_aeval {τ : Type} (x : σ → ℂ) (g : τ → MvPolynomial σ ℂ) (F : MvPolynomial τ ℂ) :
    eval x (aeval g F) = eval (fun o => eval x (g o)) F := by
  exact comp_aeval_apply g (aeval x) F
theorem up {τ : Type} (g : τ → MvPolynomial σ ℂ) (h : ∀ T, SubspaceDivisorData T → (∀ o, bilinear_indexed_matrix Y w u (g o) ∈ T) → ∀ x, x ∈ T) (p : τ → ℂ)
    (hp : ∀ F, bilinear_indexed_matrix Y w u (aeval g F) = 0 → eval p F = 0) : ∃ v ∈ hypersurface_coefficient_family Y w u, ∀ o, eval v (g o) = p o := by
  obtain ⟨χ, hχ⟩ := exists_alg_hom_of_relations _ h p fun F hF => hp F ((comp_aeval_apply g _ F).trans hF)
  have e : ∀ P, eval (fun o => χ (bilinear_indexed_matrix Y w u (X o))) P = χ (bilinear_indexed_matrix Y w u P) := fun P =>
    DFunLike.congr_fun (algHom_ext (f := aeval fun o => χ (bilinear_indexed_matrix Y w u (X o))) (g := χ.comp (bilinear_indexed_matrix Y w u)) fun o => aeval_X _ o) P
  exact ⟨_, fun P hP => by rw [e, cayley_transform_eq_iff.2 hP, map_zero], fun o => (e _).trans (hχ o)⟩
theorem gen (T : Subalgebra ℂ (BoundedProductRing Y w u)) (h : ∀ o, bilinear_indexed_matrix Y w u (X o) ∈ T) (x : BoundedProductRing Y w u) : x ∈ T := by
  obtain ⟨P, rfl⟩ := bilinear_matrix_surjective x
  induction P using MvPolynomial.induction_on with
  | C r => exact ((bilinear_indexed_matrix Y w u).commutes r).symm ▸ T.algebraMap_mem r
  | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
  | mul_X p o hp => rw [map_mul]; exact T.mul_mem hp (h o)
theorem weighted_homogeneous_integral_criterion {τ : Type} {g : τ → MvPolynomial σ ℂ} {f : MvPolynomial σ ℂ} {a k : ℕ} (hg : ∀ o, IsWeightedHomogeneous w (g o) a)
    (hf : IsWeightedHomogeneous w f (a * k)) (h : Int Y Set.univ k (fun y => eval (u y) f) fun y o => eval (u y) (g o))
    {T : Subalgebra ℂ (BoundedProductRing Y w u)} (hT : SubspaceDivisorData T) (hs : ∀ o, bilinear_indexed_matrix Y w u (g o) ∈ T) : bilinear_indexed_matrix Y w u f ∈ T := by
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h
  refine hT _ ⟨P.map (aeval fun o => (⟨_, hs o⟩ : T) : MvPolynomial τ ℂ →ₐ[ℂ] T).toRingHom, p1.map _, ?_⟩
  have h1 : bilinear_indexed_matrix Y w u (P.eval₂ (aeval g : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom f) = 0 := cayley_transform_eq_iff.2 (by
    rintro _ ⟨y, hy, l, rfl⟩
    have h2 := ValuedFieldIntegration.eval_weighted_homogeneous_smul_1 (RingHom.id ℂ) (fun m => (p2 m).1) (l ^ a) (eval (u y) f) fun o => eval (u y) (g o)
    rw [show Polynomial.eval₂ (eval₂Hom (RingHom.id ℂ) fun o => eval (u y) (g o)) _ P = 0 from projection_eq_of_bracket_eq_zero y hy, mul_zero, ← pow_mul] at h2
    rw [Polynomial.hom_eval₂, show eval _ f = _ from IntegralCoordinates_3.eval_weighted_homogeneous_scale (RingHom.id ℂ) hf l _]
    refine Eq.trans ?_ h2
    refine congrArg (fun φ => P.eval₂ φ _) (RingHom.ext fun F => (ev_aeval _ g F).trans ?_)
    exact congrArg (fun x => eval x F) (funext fun o => IntegralCoordinates_3.eval_weighted_homogeneous_scale (RingHom.id ℂ) (hg o) l _))
  rw [Polynomial.eval₂_map]
  refine Eq.trans ?_ ((Polynomial.hom_eval₂ _ _ (bilinear_indexed_matrix Y w u).toRingHom _).symm.trans h1)
  refine congrArg (fun φ => P.eval₂ φ _) (RingHom.ext fun F => ?_)
  exact (comp_aeval_apply _ T.val F).trans (comp_aeval_apply g (bilinear_indexed_matrix Y w u) F).symm
theorem algebraic_independent_iff_eval_matrix {τ : Type} {g : τ → MvPolynomial σ ℂ} (hg : ∀ o, IsWeightedHomogeneous w (g o) 1) :
    (AlgebraicIndependent ℂ fun o => bilinear_indexed_matrix Y w u (g o)) ↔ compatible_level_coordinates Y fun y o => eval (u y) (g o) := by
  classical
  rw [algebraicIndependent_iff]
  refine ⟨fun h j P hP h0 => h P ?_, fun h p hp => ?_⟩
  · rw [← comp_aeval_apply, weighted_matrix_eq_zero_iff (IntegralCoordinates_3.weighted_homogeneous_aeval (w' := 1) hg hP)]
    exact fun y hy => (ev_aeval _ g P).trans (h0 y hy)
  · rw [← comp_aeval_apply] at hp
    have h1 := (cone_aeval_homogeneous Y w u (w' := 1) hg p).symm.trans (eval_germ_of_proportional_coordinates.1 hp)
    ext μ
    have h2 := h _ _ (weightedHomogeneousComponent_isWeightedHomogeneous (w := 1) (Finsupp.weight 1 μ) p) fun y hy => by
      rw [← cone_coeff_eq_eval_weighted_component Y 1 (fun y o => eval (u y) (g o)) p ⟨y, hy⟩, h1]; rfl
    simpa [coeff_weightedHomogeneousComponent] using congrArg (fun P : MvPolynomial _ ℂ => P.coeff μ) h2

abbrev exists_nonarchimedean_approximation {τ : Type} (k : ℕ) : Option τ → ℕ := fun o => o.elim k fun _ => 1
structure MonomialPhaseOperator {τ : Type} (k n : ℕ) (H : MvPolynomial (Option τ) ℂ) : Prop where
  pos : 0 < n
  hom : IsWeightedHomogeneous (exists_nonarchimedean_approximation k) H (n * k)
  deg : (optionEquivLeft ℂ τ H).natDegree = n
  mon : (optionEquivLeft ℂ τ H).Monic
theorem exists_map_of_cone_preserving {e Δ : ℕ} [IsDomain (BoundedProductRing Y w u)] (hd : PolynomialGrowthFiltration Y w u e Δ) (γ : Fin (e + 1) → BoundedProductRing Y w u) (hγ : AlgebraicIndependent ℂ γ)
    (k : ℕ) (g : Option (Fin (e + 1)) → MvPolynomial σ ℂ) (hg : ∀ o, IsWeightedHomogeneous w (g o) (exists_nonarchimedean_approximation k o))
    (h : ∀ T, SubspaceDivisorData T → (∀ j, bilinear_indexed_matrix Y w u (g (some j)) ∈ T) → ∀ x, x ∈ T) : (AlgebraicIndependent ℂ fun j => bilinear_indexed_matrix Y w u (g (some j))) ∧
      ∃ n ≤ Δ * (e + 1) ^ e, ∃ H, MonomialPhaseOperator k n H ∧ ∀ F, bilinear_indexed_matrix Y w u (aeval g F) = 0 ↔ H ∣ F := by
  classical
  obtain ⟨hs, H, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := algebraic_independent_of_generation _ γ hγ h (bilinear_indexed_matrix Y w u (g none))
  have exists_monic_division_degree_bound : ∀ F, bilinear_indexed_matrix Y w u (aeval g F) = 0 ↔ H ∣ F := fun F => by
    rw [← ad_cube_apply_eq_ad_apply, comp_aeval_apply]
    exact Eq.congr_left (congrArg (fun x => aeval x F) (funext fun o => by cases o <;> rfl))
  obtain ⟨F, pair_eq_code_of_equality, -, f1, f2⟩ := count_1 hd k g hg
  refine ⟨hs, _, (Polynomial.natDegree_le_of_dvd (map_dvd (optionEquivLeft ℂ _) ((exists_monic_division_degree_bound F).1 (eval_germ_of_proportional_coordinates.2 f2)))
    ((map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 pair_eq_code_of_equality)).trans ((natDegree_optionEquivLeft ℂ F).le.trans f1), H,
    ⟨dot_product_singleton_words, ?_, rfl, m1⟩, exists_monic_division_degree_bound⟩
  generalize hn : (optionEquivLeft ℂ _ H).natDegree = n
  have h0 := weightedHomogeneousComponent_isWeightedHomogeneous (w := exists_nonarchimedean_approximation k) (n * k) H
  have h1 := (exists_monic_division_degree_bound _).1 ((weighted_matrix_eq_zero_iff (IntegralCoordinates_3.weighted_homogeneous_aeval hg h0)).2 fun y hy => by
    rw [ev_aeval, ← cone_coeff_eq_eval_weighted_component Y (exists_nonarchimedean_approximation k) (fun y o => eval (u y) (g o)) H ⟨y, hy⟩, ← cone_aeval_homogeneous Y w u hg,
      eval_germ_of_proportional_coordinates.1 ((exists_monic_division_degree_bound H).2 dvd_rfl)]
    rfl)
  have h2 : optionEquivLeft ℂ _ (H - weightedHomogeneousComponent (exists_nonarchimedean_approximation k) (n * k) H) = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_degree_lt (map_dvd _ (dvd_rfl.sub h1)) ?_
    rw [Polynomial.degree_eq_natDegree m1.ne_zero, hn, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    ext μ
    rw [optionEquivLeft_coeff_coeff, coeff_sub, coeff_weightedHomogeneousComponent]
    split_ifs with h3
    · simp
    rw [sub_zero, ← optionEquivLeft_coeff_coeff]
    rcases hm.eq_or_lt with rfl | hm
    · rw [← hn, m1.coeff_natDegree, coeff_one, if_neg]
      · simp
      · rintro rfl
        exact h3 (by simp [Finsupp.weight_eq_sum, Fintype.sum_option])
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hn ▸ hm)]
  rw [sub_eq_zero.1 ((map_eq_zero_iff _ (optionEquivLeft ℂ _).injective).1 h2)]
  exact h0

section
variable {τ : Type} [Fintype τ] {k n : ℕ} {H : MvPolynomial (Option τ) ℂ} (h : MonomialPhaseOperator k n H)
include h
theorem MonomialPhaseOperator.co (m : ℕ) : ((optionEquivLeft ℂ τ H).coeff m).IsHomogeneous ((n - m) * k) := by
  intro μ hμ
  rw [optionEquivLeft_coeff_coeff] at hμ
  have := h.hom hμ
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option, Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some,
    Option.elim, smul_eq_mul, mul_one, Pi.one_apply] at this ⊢
  rw [Nat.sub_mul]
  omega
omit [Fintype τ] in
theorem MonomialPhaseOperator.top : (∀ μ ∈ H.support, μ none ≤ n) ∧ H.coeff (Finsupp.single none n) = 1 := by
  refine ⟨degreeOf_le_iff.1 ((natDegree_optionEquivLeft ℂ H).symm.trans h.deg).le, ?_⟩
  rw [← optionEquivLeft_coeff_some_coeff_none, Finsupp.single_eq_same]
  conv_lhs => rw [← h.deg, h.mon.coeff_natDegree]
  simp
theorem MonomialPhaseOperator.int {a : A → ℂ} {s : A → τ → ℂ} (h0 : ∀ y ∈ Y, eval (fun o : Option τ => o.elim (a y) (s y)) H = 0) :
    Int Y Set.univ k a s := by
  exact ⟨_, h.mon, fun m => ⟨h.deg.symm ▸ h.co m, fun _ => trivial⟩, fun y hy => (opt (s y) (a y) H).trans (h0 y hy)⟩
theorem MonomialPhaseOperator.exists_uniform_valuation_bound_of_is_algebraic {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] (com_109 : 0 < k) (a : 𝔄) (s : τ → 𝔄)
    (h0 : aeval (fun o : Option τ => o.elim a s) H = 0) : a ^ n ∈ Ideal.span (Set.range s) := by
  rw [← opt, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h.mon.coeff_natDegree, map_one, one_mul, h.deg] at h0
  rw [eq_neg_of_add_eq_zero_right h0]
  refine neg_mem (sum_mem fun m hm => Ideal.mul_mem_right _ _ (Ideal.Quotient.eq_zero_iff_mem.1 ?_))
  have h1 := IntegralCoordinates_3.eval_two_scale_of_homogeneous (algebraMap ℂ (𝔄 ⧸ Ideal.span (Set.range s))) (h.co m) 0 0
  rw [zero_pow (Nat.mul_pos (Nat.sub_pos_of_lt (Finset.mem_range.1 hm)) com_109).ne', zero_mul] at h1
  refine (comp_aeval_apply s (Ideal.Quotient.mkₐ ℂ _) _).trans (Eq.trans ?_ h1)
  refine congrArg (fun x => aeval x _) (_root_.funext fun j => ?_)
  exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self j))).trans (zero_mul _).symm
theorem MonomialPhaseOperator.lift_unique_of_jacobian {G : MvPolynomial (Option τ) ℂ} (h1 : G.support ⊆ H.support) (h2 : H ∣ G) :
    G = C (G.coeff (Finsupp.single none n)) * H := by
  classical
  refine sub_eq_zero.1 ((map_eq_zero_iff _ (optionEquivLeft ℂ _).injective).1
    (Polynomial.eq_zero_of_dvd_of_degree_lt (map_dvd _ (h2.sub (dvd_mul_left _ _))) ?_))
  rw [Polynomial.degree_eq_natDegree h.mon.ne_zero, h.deg, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  ext μ
  rw [optionEquivLeft_coeff_coeff, coeff_sub, coeff_C_mul]
  by_cases h3 : μ.optionElim m ∈ H.support
  · have h4 : m = n := le_antisymm (by simpa using h.top.1 _ h3) hm
    rw [mem_support_iff, ← optionEquivLeft_coeff_coeff, h4, ← h.deg, h.mon.coeff_natDegree, coeff_one] at h3
    rw [← (ite_ne_right_iff.1 h3).1, h4, show Finsupp.optionElim n (0 : τ →₀ ℕ) = Finsupp.single none n from
      Finsupp.ext fun o => by cases o <;> simp, h.top.2]
    simp
  · simp [notMem_support_iff.1 h3, notMem_support_iff.1 fun h => h3 (h1 h)]
end

theorem comp {π : Type} [Fintype π] {g : π → MvPolynomial σ ℂ} {d : π → ℕ} (hg : ∀ p, IsWeightedHomogeneous w (g p) (d p))
    {P : MvPolynomial σ ℂ} {N : ℕ} (hP : IsWeightedHomogeneous w P N) (hN : ∀ p, d p ≤ N)
    (h : bilinear_indexed_matrix Y w u P ∈ Ideal.span (Set.range fun p => bilinear_indexed_matrix Y w u (g p))) : ∃ a : π → MvPolynomial σ ℂ,
      (∀ p, IsWeightedHomogeneous w (a p) (N - d p)) ∧ ∀ y ∈ Y, eval (u y) P = ∑ p, eval (u y) (a p) * eval (u y) (g p) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  choose a ha using fun p => bilinear_matrix_surjective (c p)
  refine ⟨fun p => weightedHomogeneousComponent w (N - d p) (a p), fun p =>
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, fun y hy => ?_⟩
  have h1 : bilinear_indexed_matrix Y w u (∑ p, a p * g p) = bilinear_indexed_matrix Y w u P := by
    rw [← hc, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_mul, ha]
  have h2 : (con_100 Y w u (∑ p, a p * g p) ⟨y, hy⟩).coeff N = (con_100 Y w u P ⟨y, hy⟩).coeff N := by
    rw [← sub_eq_zero, ← map_sub, eval_germ_of_proportional_coordinates, map_sub, sub_eq_zero] at h1
    rw [h1]
  rw [homogeneous_aeval_mul_variable Y w u hP, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_self, one_mul, map_sum, Finset.sum_apply,
    Polynomial.finsetSum_coeff] at h2
  refine h2.symm.trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [map_mul, Pi.mul_apply, homogeneous_aeval_mul_variable Y w u (hg p), ← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow',
    if_pos (hN p), cone_coeff_eq_eval_weighted_component]
theorem exists_finite_valuation_neighborhood {π α : Type} [Fintype π] {e Δ : ℕ} (hd : PolynomialGrowthFiltration Y w u e Δ) (g : (α → ℂ) → π → MvPolynomial σ ℂ) (d : π → ℕ)
    (hg : ∀ c p, IsWeightedHomogeneous w (g c p) (d p)) (b : ℕ)
    (hb : ∀ y ∈ Y, ∀ p, ∃ q : MvPolynomial α ℂ, q.totalDegree ≤ b ∧ ∀ c, eval (u y) (g c p) = eval c q) (N : ℕ) (hN : ∀ p, d p ≤ N)
    (c₀ : α → ℂ) (h : ∀ P, IsWeightedHomogeneous w P N → bilinear_indexed_matrix Y w u P ∈ Ideal.span (Set.range fun p => bilinear_indexed_matrix Y w u (g c₀ p))) :
    ∃ q : MvPolynomial α ℂ, eval c₀ q ≠ 0 ∧ q.totalDegree ≤ Δ * (N + 1) ^ e * b ∧ ∀ c, eval c q ≠ 0 → ∀ P,
      IsWeightedHomogeneous w P N → bilinear_indexed_matrix Y w u P ∈ Ideal.span (Set.range fun p => bilinear_indexed_matrix Y w u (g c p)) := by
  obtain ⟨r, r1, I, ⟨J, blo_104⟩, r2⟩ := exists_nonzero_balancing_minor (fun (y : Y) (P : {P // IsWeightedHomogeneous w P N}) => eval (u y) P.1) _
    fun r J => hd N r _ fun i => (J i).2
  choose a a1 a2 using fun i => comp (hg c₀) (J i).2 hN (h _ (J i).2)
  choose q bracket_quadratic_form_le definable_formula_exists_arrays using fun (y : Y) p => hb y y.2 p
  let J' : (α → ℂ) → Fin r → {P // IsWeightedHomogeneous w P N} := fun c i => ⟨∑ p, a i p * g c p,
    IsWeightedHomogeneous.sum _ _ _ fun p _ => Nat.sub_add_cancel (hN p) ▸ (a1 i p).mul (hg c p)⟩
  have e1 : ∀ c, eval c (of fun j i => ∑ p, C (eval (u (I j)) (a i p)) * q (I j) p).det =
      IntegralLinearIndependence.exi_136 (fun (y : Y) (P : {P // IsWeightedHomogeneous w P N}) => eval (u y) P.1) I (J' c) := fun c => by
    rw [RingHom.map_det]
    exact congrArg det (Matrix.ext fun j i => by simp [J', definable_formula_exists_arrays])
  refine ⟨_, (e1 c₀).trans_ne fun h0 => blo_104 (Eq.trans (congrArg det (Matrix.ext fun j i => ?_)) h0), ?_, fun c hc P hP => ?_⟩
  · simpa [J'] using a2 i _ (I j).2
  · rw [det_apply]
    refine totalDegree_finsetSum_le fun τ _ => (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ b fun j _ => ?_).trans (by simpa using Nat.mul_le_mul_right b r1)))
    exact totalDegree_finsetSum_le fun p _ => (totalDegree_mul _ _).trans (by simpa using bracket_quadratic_form_le _ _)
  · obtain ⟨x, hx⟩ := r2 _ (e1 c ▸ hc) ⟨P, hP⟩
    have := (weighted_matrix_eq_zero_iff (Y := Y) (u := u) (hP.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun i _ => (J' c i).2.C_mul (x i)))).2
      fun y hy => by simpa [sub_eq_zero] using hx ⟨y, hy⟩
    rw [map_sub, sub_eq_zero] at this
    simp only [this, J', map_sum, map_mul]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (sum_mem fun p _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, rfl⟩))
theorem exists_fiber_sum_ge_div [Fintype σ] (𝔞 : Ideal (BoundedProductRing Y w u)) (n N : ℕ) (h : ∀ o, bilinear_indexed_matrix Y w u (X o) ^ n ∈ 𝔞) (hN : ∑ o, n * w o < N)
    (P : MvPolynomial σ ℂ) (hP : IsWeightedHomogeneous w P N) : bilinear_indexed_matrix Y w u P ∈ 𝔞 := by
  classical
  rw [P.as_sum, map_sum]
  refine sum_mem fun μ hμ => ?_
  rw [← hP (mem_support_iff.1 hμ), Finsupp.weight_eq_sum] at hN
  obtain ⟨o, -, ho⟩ := Finset.exists_lt_of_sum_lt hN
  rw [monomial_eq, Finsupp.prod_pow, map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ o), map_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_pow_mem _ (h o) (Nat.lt_of_mul_lt_mul_right ho).le))
theorem projective_specialization_bound [Fintype σ] [IsDomain (BoundedProductRing Y 1 u)] {π : Type} [Fintype π] {g : π → MvPolynomial σ ℂ}
    (hg : ∀ p, IsWeightedHomogeneous 1 (g p) 1) (N : ℕ) (h : ∀ P, IsWeightedHomogeneous 1 P (N + 1) →
      bilinear_indexed_matrix Y 1 u P ∈ Ideal.span (Set.range fun p => bilinear_indexed_matrix Y 1 u (g p))) (T : Subalgebra ℂ (BoundedProductRing Y 1 u)) (hT : SubspaceDivisorData T)
    (hs : ∀ p, bilinear_indexed_matrix Y 1 u (g p) ∈ T) : ∀ x, x ∈ T := by
  refine gen T fun o => ?_
  by_cases zero_dependent_over_transport : bilinear_indexed_matrix Y 1 u (X o) = 0
  · exact zero_dependent_over_transport ▸ T.zero_mem
  refine exists_uniform_representation_parameters T hT ((homogeneousSubmodule σ ℂ N).map (bilinear_indexed_matrix Y 1 u).toLinearMap) ((homogeneousSubmodule_fg σ ℂ N).map _)
    ⟨_, ⟨X o ^ N, isHomogeneous_X_pow o N, map_pow (bilinear_indexed_matrix Y 1 u) _ _⟩, pow_ne_zero N zero_dependent_over_transport⟩ _ hs _ ?_
  rintro _ ⟨P, hP, rfl⟩
  have h1 : IsWeightedHomogeneous 1 (P * X o) (N + 1) := IsWeightedHomogeneous.mul hP (isWeightedHomogeneous_X ℂ 1 o)
  obtain ⟨a, a1, a2⟩ := comp hg h1 (fun _ => by omega) (h _ h1)
  have := (weighted_matrix_eq_zero_iff (Y := Y) (u := u) (h1.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun p _ => (a1 p).mul (hg p)))).2
    fun y hy => by rw [map_sub, a2 y hy]; simp
  simp only [map_sub, sub_eq_zero, map_mul, map_sum] at this
  exact ⟨fun p => bilinear_indexed_matrix Y 1 u (a p), fun p => ⟨a p, a1 p, rfl⟩, this⟩

end finite_scale_index.polynomial_differential_condition_15.A
