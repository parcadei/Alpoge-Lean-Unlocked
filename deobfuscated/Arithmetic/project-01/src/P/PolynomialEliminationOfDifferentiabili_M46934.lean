import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section

namespace SiegelGeometry.DifferentialMatrices

open MvPolynomial

private theorem differentiable_on_polynomial_eval_1 {ι : Type} (G : ℂ → ι → ℂ)
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) (p : MvPolynomial ι ℂ) :
    DifferentiableOn ℂ (fun t => MvPolynomial.eval (G t) p) (Metric.ball 0 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hG i)

private theorem holomorphic_product_zero_on_disc {h₁ h₂ : ℂ → ℂ}
    (d₁ : DifferentiableOn ℂ h₁ (Metric.ball 0 1)) (d₂ : DifferentiableOn ℂ h₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, h₁ t * h₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, h₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, h₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₀, ht₀, h_ne_188⟩, ⟨t₁, ht₁, h_loc_15711⟩⟩ := hc
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have exi_115 : h₂ =ᶠ[nhds t₀] 0 := by
    have hcont : ContinuousAt h₁ t₀ := (d₁.differentiableAt (hopen.mem_nhds ht₀)).continuousAt
    filter_upwards [hcont.eventually_ne h_ne_188, hopen.mem_nhds ht₀] with t ht hb
    exact (mul_eq_zero.1 (h t hb)).resolve_left ht
  exact h_loc_15711 ((d₂.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected ht₀ exi_115 ht₁)

private theorem complex_family_growth_sum_elim {κ κ' : Type} (r n : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ)
    (e : κ' ≃ Fin n) (hr : complex_family_growth r s) : complex_family_growth (r + n) fun t => Sum.elim (s t) (f t) := by
  classical
  intro j
  by_cases hj : Function.Injective j
  · have : Fintype κ' := Fintype.ofEquiv _ e.symm
    let S := Finset.univ.filter fun i => ∃ k, j i = Sum.inl k
    let T := Finset.univ.filter fun i => ¬ ∃ k, j i = Sum.inl k
    have hT : T.card ≤ n := by
      have hsub : T.image j ⊆ Finset.univ.map Function.Embedding.inr := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        have hi' := (Finset.mem_filter.1 hi).2
        rcases hji : j i with k | k
        · exact absurd ⟨k, hji⟩ hi'
        · simp
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hj, Finset.card_map, Finset.card_univ,
        Fintype.card_congr e, Fintype.card_fin] at this
    have hS : r + 1 ≤ S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin (r + n + 1) => ∃ k, j i = Sum.inl k)
      rw [Finset.card_univ, Fintype.card_fin] at h
      have hST : S.card + T.card = r + n + 1 := h
      omega
    obtain ⟨emb⟩ : Nonempty (Fin (r + 1) ↪ S) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hS)
    have hk : ∀ i, ∃ k, j (emb i) = Sum.inl k := fun i => (Finset.mem_filter.1 (emb i).2).2
    choose k hk using hk
    obtain ⟨P, hP0, hP⟩ := hr k
    have hinj : Function.Injective fun i => ((emb i : S) : Fin (r + n + 1)) :=
      Subtype.val_injective.comp emb.injective
    refine ⟨rename (fun i => ((emb i : S) : Fin (r + n + 1))) P,
      fun h => hP0 (rename_injective _ hinj (by rw [h, map_zero])), fun t ht => ?_⟩
    rw [eval_rename]
    convert hP t ht using 2
    congr 1
    funext i
    simp [hk]
  · simp only [Function.Injective, not_forall] at hj
    obtain ⟨a, b, hab, eva_108⟩ := hj
    refine ⟨X a - X b, ?_, fun t _ => by simp [hab]⟩
    rw [sub_ne_zero]
    exact fun h => eva_108 (X_injective h)


section h_arg_9250

variable {ι : Type} (G : ℂ → ι → ℂ)

private def disk_coordinate (i : ι) : Metric.ball (0 : ℂ) 1 → ℂ := fun x => G x i

private abbrev unit_disc_subalgebra : Subalgebra ℂ (Metric.ball (0 : ℂ) 1 → ℂ) :=
  (aeval (disk_coordinate G)).range

private def unit_disc_coordinate (i : ι) : unit_disc_subalgebra G := (aeval (disk_coordinate G)).rangeRestrict (X i)

private def eval_section_at_point (y : Metric.ball (0 : ℂ) 1) : unit_disc_subalgebra G →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (unit_disc_subalgebra G).val

private theorem eval_range_restrict_aeval (y : Metric.ball (0 : ℂ) 1) (p : MvPolynomial ι ℂ) :
    eval_section_at_point G y ((aeval (disk_coordinate G)).rangeRestrict p) = MvPolynomial.eval (G y) p := by
  show (Pi.evalAlgHom ℂ (fun _ => ℂ) y) (aeval (disk_coordinate G) p) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem eval_coordinate_section (y : Metric.ball (0 : ℂ) 1) (i : ι) :
    eval_section_at_point G y (unit_disc_coordinate G i) = G y i := by
  simp [unit_disc_coordinate, eval_range_restrict_aeval]

private theorem eval_section_aeval {σ : Type} (y : Metric.ball (0 : ℂ) 1) (e : σ → unit_disc_subalgebra G)
    (P : MvPolynomial σ ℂ) :
    eval_section_at_point G y (aeval e P) = MvPolynomial.eval (fun i => eval_section_at_point G y (e i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem section_eq_zero_iff_eval_eq_zero (a : unit_disc_subalgebra G) : a = 0 ↔ ∀ y, eval_section_at_point G y a = 0 := by
  constructor
  · rintro rfl y
    exact map_zero _
  · intro h
    apply Subtype.ext
    funext y
    exact h y

private theorem unit_disc_no_zero_divisors
    (hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1)) :
    NoZeroDivisors (unit_disc_subalgebra G) := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨p, rfl⟩ := (aeval (disk_coordinate G)).rangeRestrict_surjective a
  obtain ⟨q, rfl⟩ := (aeval (disk_coordinate G)).rangeRestrict_surjective b
  have hmul : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      MvPolynomial.eval (G t) p * MvPolynomial.eval (G t) q = 0 := by
    intro t ht
    have := congrArg (eval_section_at_point G ⟨t, ht⟩) hab
    rwa [map_mul, map_zero, eval_range_restrict_aeval, eval_range_restrict_aeval] at this
  rcases holomorphic_product_zero_on_disc (differentiable_on_polynomial_eval_1 G hG p)
    (differentiable_on_polynomial_eval_1 G hG q) hmul with h | h
  · left
    rw [section_eq_zero_iff_eval_eq_zero]
    intro y
    rw [eval_range_restrict_aeval]
    exact h y y.2
  · right
    rw [section_eq_zero_iff_eval_eq_zero]
    intro y
    rw [eval_range_restrict_aeval]
    exact h y y.2

private theorem unit_disc_nontrivial : Nontrivial (unit_disc_subalgebra G) :=
  nontrivial_of_ne 1 0 fun h => by
    have := congrArg (eval_section_at_point G ⟨0, Metric.mem_ball_self one_pos⟩) h
    simp at this

private theorem eq_zero_of_eval_vanishes_on_ball {σ : Type} (m : σ → ι) :
    AlgebraicIndependent ℂ (fun i => unit_disc_coordinate G (m i)) ↔
      ∀ P : MvPolynomial σ ℂ, (∀ t ∈ Metric.ball (0 : ℂ) 1,
        MvPolynomial.eval (fun i => G t (m i)) P = 0) → P = 0 := by
  rw [algebraicIndependent_iff]
  refine forall_congr' fun P => imp_congr_left ?_
  rw [section_eq_zero_iff_eval_eq_zero]
  simp only [eval_section_aeval, eval_coordinate_section]
  exact ⟨fun h t ht => h ⟨t, ht⟩, fun h y => h y y.2⟩

end h_arg_9250

private theorem exists_specialized_polynomial_relation {κ κ' : Type} [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ)
    (f : ℂ → κ' → ℂ) (hs : DifferentiablePointGerm s) (hf : DifferentiablePointGerm f) (hr : complex_family_growth r s)
    (halg : ∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (MvPolynomial.eval (s t)) ≠ 0) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (MvPolynomial.eval (s t))).eval (f t j) = 0) :
    complex_family_growth r f := by
  classical
  set G : ℂ → κ ⊕ κ' → ℂ := fun t => Sum.elim (s t) (f t)
  have hG : ∀ i, DifferentiableOn ℂ (fun t => G t i) (Metric.ball 0 1) := by
    rintro (k | k)
    · exact hs k
    · exact hf k
  have := unit_disc_no_zero_divisors G hG
  have := unit_disc_nontrivial G
  have : FaithfulSMul ℂ (unit_disc_subalgebra G) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).mpr (algebraMap ℂ _).injective
  let T : Set (unit_disc_subalgebra G) := Set.range fun k => unit_disc_coordinate G (Sum.inl k)
  let B := Algebra.adjoin ℂ T
  have hleft : ∀ k, IsAlgebraic B (unit_disc_coordinate G (Sum.inl k)) := fun k =>
    isAlgebraic_algebraMap (⟨unit_disc_coordinate G (Sum.inl k), Algebra.subset_adjoin ⟨k, rfl⟩⟩ : B)
  have hright : ∀ j, IsAlgebraic B (unit_disc_coordinate G (Sum.inr j)) := by
    intro j
    obtain ⟨P, ⟨t₀, ht₀, eva_108⟩, hP⟩ := halg j
    let θ : MvPolynomial κ ℂ →ₐ[ℂ] B :=
      aeval fun k => ⟨unit_disc_coordinate G (Sum.inl k), Algebra.subset_adjoin ⟨k, rfl⟩⟩
    have hθ : ∀ y c, eval_section_at_point G y (θ c : unit_disc_subalgebra G) = MvPolynomial.eval (s y) c := by
      intro y c
      have : (θ c : unit_disc_subalgebra G) = aeval (fun k => unit_disc_coordinate G (Sum.inl k)) c := by
        show B.val (θ c) = _
        rw [← AlgHom.comp_apply, comp_aeval]
        rfl
      rw [this, eval_section_aeval]
      simp only [eval_coordinate_section]
      rfl
    refine ⟨P.map (θ : MvPolynomial κ ℂ →+* B), fun h0 => eva_108 ?_, ?_⟩
    · ext n : 1
      have := congrArg (fun Q => eval_section_at_point G ⟨t₀, ht₀⟩ ((Q.coeff n : B) : unit_disc_subalgebra G)) h0
      simpa [Polynomial.coeff_map, hθ] using this
    · rw [section_eq_zero_iff_eval_eq_zero]
      intro y
      rw [Polynomial.aeval_def, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
        Polynomial.eval₂_map]
      have h_loc_16034 : ((eval_section_at_point G y : unit_disc_subalgebra G →+* ℂ).comp
          (algebraMap B (unit_disc_subalgebra G))).comp (θ : MvPolynomial κ ℂ →+* B) =
            MvPolynomial.eval (s y) := RingHom.ext fun c => hθ y c
      rw [h_loc_16034, AlgHom.coe_toRingHom, eval_coordinate_section, ← Polynomial.eval_map]
      exact hP y y.2
  have : Algebra.IsAlgebraic B (unit_disc_subalgebra G) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨p, rfl⟩ := (aeval (disk_coordinate G)).rangeRestrict_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : (aeval (disk_coordinate G)).rangeRestrict (C c) =
          algebraMap B (unit_disc_subalgebra G) (algebraMap ℂ B c) := by
        rw [← IsScalarTower.algebraMap_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rw [this]
      exact isAlgebraic_algebraMap _
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with k | k
      · exact hleft k
      · exact hright k
  obtain ⟨u, h_loc_1774, hu⟩ := exists_isTranscendenceBasis_subset (R := ℂ) T
  have hcard : Cardinal.mk u ≤ r := by
    have hfin : u.Finite := (Set.finite_range _).subset h_loc_1774
    have := hfin.fintype
    rw [Cardinal.mk_fintype, Nat.cast_le]
    by_contra hlt
    push Not at hlt
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (r + 1)) (β := u)
      (by simpa using hlt)
    have hk : ∀ i, ∃ k, unit_disc_coordinate G (Sum.inl k) = ((emb i : u) : unit_disc_subalgebra G) :=
      fun i => h_loc_1774 (emb i).2
    choose k hk using hk
    obtain ⟨P, hP0, hP⟩ := hr k
    have hind : AlgebraicIndependent ℂ (fun i => unit_disc_coordinate G (Sum.inl (k i))) := by
      have := hu.1.comp emb emb.injective
      convert this using 1
      funext i
      exact hk i
    exact hP0 ((eq_zero_of_eval_vanishes_on_ball G _).1 hind P hP)
  intro j
  by_contra hno
  push Not at hno
  have hind : AlgebraicIndependent ℂ (fun i => unit_disc_coordinate G (Sum.inr (j i))) := by
    rw [eq_zero_of_eval_vanishes_on_ball]
    intro P hP
    by_contra hP0
    obtain ⟨t, ht, eva_108⟩ := hno P hP0
    exact eva_108 (hP t ht)
  have h1 := hind.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin, ← hu.cardinalMk_eq_trdeg] at h1
  have h2 := h1.trans hcard
  norm_cast at h2
  omega

end SiegelGeometry.DifferentialMatrices

theorem SiegelGeometry.DifferentialMatrices.polynomial_elimination_of_differentiability : SiegelGeometry.extension_elimination_condition := by
  intro κ κ' _ r s f hs hf hr
  exact ⟨fun n e => SiegelGeometry.DifferentialMatrices.complex_family_growth_sum_elim r n s f e hr, SiegelGeometry.DifferentialMatrices.exists_specialized_polynomial_relation r s f hs hf hr⟩
