module

public import P.ExistsBoundAfterMatrixMap_M00506
public import P.AevalPreservesCongruence_M60759

@[expose] public section

open Finset Filter Topology

namespace Ari_102.bombieri_lang_height_hypothesis

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def mul_volume_ball_le_lintegral_of_circle_average (F : MonotoneTensorFunctional P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : IsCompatibleSplitIndex (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.exi_108 (Sum.elim id (σ ω))).val x

variable (F : MonotoneTensorFunctional P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem projection_action_nonneg (hw : ∀ ω, 0 ≤ w ω) (x : IsCompatibleSplitIndex (P ⊕ Z)) : 0 ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (MonotoneTensorFunctional.nonneg_of_invariant_approximation _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem projection_coloring_push (x : IsCompatibleSplitIndex (P ⊕ Z)) : mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (push x.y x.T) id) = mul_volume_ball_le_lintegral_of_circle_average F w σ x :=
  sum_congr rfl fun ω _ => congrArg (w ω * ·) ((F.exi_108 (Sum.elim id (σ ω))).push' x.y x.T id)

theorem projection_action_add {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (exists_bounded_integer_kernel_generators S T) id) = mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section S id) + mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section T id) := by
  simp only [mul_volume_ball_le_lintegral_of_circle_average, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (MonotoneTensorFunctional.mul _ S T id hS hT)

theorem projection_action_trivial : mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have := (F.exi_108 (Sum.elim id (σ ω))).exists_adjoin_coeffs_of_valuation_cover (A := Unit) (id : P ⊕ Z → P ⊕ Z)
  have e : finite_product_integrality (A := Unit) (univ : Finset (P ⊕ Z)) = fun _ => 1 := funext fun z => by simp [finite_product_integrality]
  rw [e, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero] at this
  rw [this, mul_zero]

theorem lifted_evaluation_value_le [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) (s : Z → P) :
    F.val (is_term_eval_section (PadicComplexValuation.exists_alg_equiv_of_fixed_values f W) id) ≤ F.val (is_term_eval_section W (Sum.elim id s)) := by
  refine le_trans ?_ (F.exists_residue_specialization (S := PadicComplexValuation.affine_lie_morphism_of_torsion_fixed Z (PadicComplexValuation.exists_alg_equiv_of_fixed_values f W)) (polynomial_lift_family f W) (Sum.elim id s))
  exact F.weighted_pullback_factorization (Sum.elim id s) (PadicComplexValuation.exists_alg_equiv_of_fixed_values f W) (PadicComplexValuation.affine_lie_morphism_of_torsion_fixed Z (PadicComplexValuation.exists_alg_equiv_of_fixed_values f W)) (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; rfl) id

theorem projection_coloring_bound [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {X : Type} [Fintype X]
    (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) : F.val (is_term_eval_section (PadicComplexValuation.exists_alg_equiv_of_fixed_values f W) id) ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section W id) :=
  calc F.val (is_term_eval_section (PadicComplexValuation.exists_alg_equiv_of_fixed_values f W) id) = ∑ ω, w ω * F.val (is_term_eval_section (PadicComplexValuation.exists_alg_equiv_of_fixed_values f W) id) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (lifted_evaluation_value_le F f W (σ                               ω)) (hw ω)

def weighted_polynomial_majorants (w : Ω → ℝ) (G : ℝ) : Set (FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section b.1.f id) / G) ≤ b.2)}

theorem weighted_majorant_family [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    MultiplicativeMajorantFamily (F.weighted_polynomial_size id G) (weighted_polynomial_majorants F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (fun _ : P ⊕ Z → Unit => 1) id) / G) ≤ 1
    rw [projection_action_trivial, zero_div, Real.exp_zero]⟩
  mul b hb b' hb' := ⟨mul_pos hb.1 hb'.1, fun h => by
    have h₁ : b.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_left (congrFun e _) _)
    have h₂ : b'.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_right _ (congrFun e _))
    show Real.exp (mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (exists_bounded_integer_kernel_generators b.1.f b'.1.f) id) / G) ≤ b.2 * b'.2
    rw [projection_action_add F σ h₁ h₂, add_div, Real.exp_add]
    exact mul_le_mul (hb.2 h₁) (hb'.2 h₂) (Real.exp_pos _).le hb.1.le⟩
  pos b hb := hb.1
  le b hb f := by
    unfold MonotoneTensorFunctional.weighted_polynomial_size
    split_ifs with h
    · exact hb.1.le
    · have h₁ : b.1.f ≠ 0 := fun e => h (funext fun x => by simp [PadicComplexValuation.exists_alg_equiv_of_fixed_values, e])
      exact (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (projection_coloring_bound F σ hw hw1 f _) hG.le)).trans (hb.2 h₁)

omit [Fintype Z] [DecidableEq Z] in
theorem push_preserves_value {G : ℝ} (hG : 0 < G) (x : IsCompatibleSplitIndex P) :
    G * Real.log (F.weighted_polynomial_size id G (FiniteModularCombinatorics.first_factor_relation_of_product (push x.y x.T))) = F.val x := by
  have hx : F.val (is_term_eval_section (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold MonotoneTensorFunctional.weighted_polynomial_size
  split_ifs with h
  · have h' : push x.y x.T = 0 := h
    rw [← hx, h', F.zero, Real.log_zero, mul_zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne', hx]

theorem exists_extension_le_projection_coloring [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x := by
  have hs : 0 < F.g (id : P → P) + 1 := by linarith [F.g_nonneg_1 (id : P → P)]
  obtain ⟨φ, hφ, hu, height_matrix_bound_of_local_estimates⟩ := (weighted_majorant_family F σ hw hw1 hs).exists_bounded_germ_functional (F.weighted_size_germ_bound id (by linarith) hs)
  obtain ⟨G, hG⟩ := MonotoneTensorFunctional.pushforward_factor_comparison hφ
  refine ⟨G.eval_weighted_homogeneous_scale _ hs.le, MonotoneTensorFunctional.ext (funext fun x => ?_), fun x => ?_⟩
  · rw [← push_preserves_value F hs x, ← height_matrix_bound_of_local_estimates]
    exact congrArg (_ * ·) (hG _)
  · by_cases hT : x.T = 0
    · have : G.val x = 0 := (congrArg (fun T => G.val (is_term_eval_section T x.y)) hT).trans (G.zero _)
      rw [MonotoneTensorFunctional.weighted_scale_apply, this, mul_zero]
      exact projection_action_nonneg F σ hw x
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hT x.y)
      have hle := hu (FiniteModularCombinatorics.first_factor_relation_of_product (push x.y x.T), Real.exp (mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (push x.y x.T) id) / (F.g id + 1)))
        ⟨Real.exp_pos _, fun _ => le_rfl⟩
      rw [MonotoneTensorFunctional.weighted_scale_apply, hG, ← le_div_iff₀' hs, ← projection_coloring_push,
        Real.log_le_iff_le_exp (one_pos.trans_le (hφ.one_le_log_norm_discr_sum _ t ht))]
      exact hle

end finite

structure TensorFunctionalClosure (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, MonotoneTensorFunctional Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : MonotoneTensorFunctional Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.exi_108 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z] (F : MonotoneTensorFunctional P)
    (σ : Ω → Z → P), 𝒞 F → ∃ G : MonotoneTensorFunctional (P ⊕ Z), 𝒞 G ∧ G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x

theorem TensorFunctionalClosure.weighted_sum_on_count_fibre [Nonempty P] {𝒞 : ∀ {Q : Type}, MonotoneTensorFunctional Q → Prop} (h𝒞 : TensorFunctionalClosure w 𝒞) (hF : 𝒞 F)
    (s : Finset (P ⊕ Z)) : ∃ G : MonotoneTensorFunctional (P ⊕ Z), 𝒞 G ∧
      (∀ x : IsCompatibleSplitIndex P, (∀ v, .inl (x.y v) ∈ s) → (G.exi_108 Sum.inl).val x = F.val x) ∧
      ∀ x : IsCompatibleSplitIndex (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x := by
  classical
  inhabit P
  let A := Option s.toLeft ⊕ Ω × s.toRight
  let ι : A → P := Sum.elim (fun o => o.elim default Subtype.val) fun q => σ q.1 q.2
  let ρ : P → A := fun p => .inl (if h : p ∈ s.toLeft then some ⟨p, h⟩ else none)
  let τ : P ⊕ Z → A ⊕ s.toRight := Sum.elim (fun p => .inl (ρ p))
    fun z => if h : z ∈ s.toRight then .inr ⟨z, h⟩ else .inl default
  have hρ : ∀ p, .inl p ∈ s → ι (ρ p) = p := fun p hp => by simp [ι, ρ, hp]
  obtain ⟨G, hmem, hG, hle⟩ := h𝒞.ext (F.exi_108 ι) (fun ω (z : s.toRight) => (.inr (ω, z) : A)) (h𝒞.comap ι hF)
  refine ⟨G.exi_108 τ, h𝒞.comap τ hmem, fun x hx => ?_, fun x hx => ?_⟩
  · have e : ι ∘ ρ ∘ x.y = x.y := funext fun v => hρ _ (hx v)
    calc ((G.exi_108 τ).exi_108 Sum.inl).val x = (G.exi_108 Sum.inl).val (is_term_eval_section x.T (ρ ∘ x.y)) := rfl
      _ = F.val (is_term_eval_section x.T (ι ∘ ρ ∘ x.y)) := by rw [hG]; rfl
      _ = F.val x := by rw [e]
  · refine (hle (is_term_eval_section x.T (τ ∘ x.y))).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    have e : ι ∘ Sum.elim id (fun z : s.toRight => (.inr (ω, z) : A)) ∘ τ ∘ x.y = Sum.elim id (σ ω) ∘ x.y := by
      funext v
      have wed_100 := hx v
      simp only [Function.comp]
      rcases hy : x.y v with p | z <;> rw [hy] at wed_100
      · exact hρ p wed_100
      · simp [ι, τ, wed_100]
    exact congrArg (fun y => w ω * F.val (is_term_eval_section x.T y)) e

theorem eventually_contains_coordinates {Q : Type} (x : IsCompatibleSplitIndex Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  filter_upwards [eventually_ge_atTop (univ.image x.y)] with s hs v
  exact hs (mem_image_of_mem _ (mem_univ v))

theorem TensorFunctionalClosure.exists_bounded_tensor_extension [Nonempty P] {𝒞 : ∀ {Q : Type}, MonotoneTensorFunctional Q → Prop} (h𝒞 : TensorFunctionalClosure w 𝒞) (hmem : 𝒞 F) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), (∀ O, (∀ H : MonotoneTensorFunctional (P ⊕ Z), 𝒞 H → H.dist_le_of_observable_family_close O) → G.dist_le_of_observable_family_close O) ∧ G.exi_108 Sum.inl = F ∧
      ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x := by
  classical
  choose H hH hF hle using h𝒞.weighted_sum_on_count_fibre F σ hmem
  let 𝒰 : Ultrafilter (Finset (P ⊕ Z)) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset (P ⊕ Z))) ≤ atTop := Ultrafilter.of_le _
  have exi_115 : ∀ x, ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), (H s).val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x := fun x =>
    ((eventually_contains_coordinates x).filter_mono h𝒰).mono fun s hs => hle s x hs
  obtain ⟨G, hG, orbit_height⟩ := MonotoneTensorFunctional.exists_pointwise_approximation 𝒰 H fun p q => ⟨_, (exi_115 _).mono fun s hs =>
    div_le_div_of_nonneg_right hs (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O h => orbit_height O (.of_forall fun s => h _ (hH s)), MonotoneTensorFunctional.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) (exi_115 x)⟩
  refine tendsto_nhds_unique (hG (is_term_eval_section x.T (Sum.inl ∘ x.y))) (tendsto_const_nhds.congr' ?_)
  exact ((eventually_contains_coordinates (is_term_eval_section x.T (Sum.inl ∘ x.y))).filter_mono h𝒰).mono fun s hs => (hF s x hs).symm

theorem exists_tensor_extension_nonempty [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x :=
  have all : TensorFunctionalClosure w fun _ => True :=
    ⟨fun _ _ => trivial, fun F σ _ => (exists_extension_le_projection_coloring F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩
  (all.exists_bounded_tensor_extension F σ trivial).imp fun _ h => h.2

theorem exists_dominated_extension [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : MonotoneTensorFunctional (P ⊕ Z), (∀ O, F.dist_le_of_observable_family_close O → G.dist_le_of_observable_family_close O) ∧
    G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x := by
  rcases isEmpty_or_nonempty Ω with h_mem_2487 | ⟨⟨h_loc_16306⟩⟩
  · simp at hw1
  refine ⟨F.exi_108 (Sum.elim id (σ h_loc_16306)), fun O h => MonotoneTensorFunctional.dist_le_of_observable_family_close.exi_108 h _, MonotoneTensorFunctional.ext rfl, fun x => le_of_eq ?_⟩
  rw [← one_mul (MonotoneTensorFunctional.val _ x), ← hw1, sum_mul]
  exact sum_congr rfl fun ω _ => congrArg (fun y => w ω * F.val (is_term_eval_section x.T y)) (Subsingleton.elim ..)

theorem exists_tensor_extension_empty [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x :=
  (exists_dominated_extension F σ hw1).imp fun _ h => h.2

end Ari_102.bombieri_lang_height_hypothesis
