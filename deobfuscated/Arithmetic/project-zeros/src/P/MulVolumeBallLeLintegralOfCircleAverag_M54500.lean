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

theorem projection_coloring_push (x : IsCompatibleSplitIndex (P ⊕ Z)) : mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (push x.y x.T) id) = mul_volume_ball_le_lintegral_of_circle_average F w σ x := by
  simp only [mul_volume_ball_le_lintegral_of_circle_average, MonotoneTensorFunctional.push']; rfl

theorem projection_action_add {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (exists_bounded_integer_kernel_generators S T) id) = mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section S id) + mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section T id) := by
  simp only [mul_volume_ball_le_lintegral_of_circle_average, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => by rw [MonotoneTensorFunctional.mul _ S T id hS hT]

theorem projection_action_trivial : mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  have : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = finite_product_integrality (A := Unit) univ :=
    funext fun z => by simp [finite_product_integrality]
  simp [mul_volume_ball_le_lintegral_of_circle_average, this, MonotoneTensorFunctional.exists_adjoin_coeffs_of_valuation_cover]

theorem lifted_evaluation_value_le [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ)
    (s : Z → P) : F.val (is_term_eval_section (PadicComplexValuation.exists_alg_equiv_of_fixed_values f W) id) ≤ F.val (is_term_eval_section W (Sum.elim id s)) :=
  (F.weighted_pullback_factorization (Sum.elim id s) _ (PadicComplexValuation.affine_lie_morphism_of_torsion_fixed Z (PadicComplexValuation.exists_alg_equiv_of_fixed_values f W)) (fun _ _ => 1) (fun _ x => x)
    (fun z => by simp [PadicComplexValuation.affine_lie_morphism_of_torsion_fixed]) id).trans (F.exists_residue_specialization (polynomial_lift_family f W) _)

def weighted_polynomial_majorants (w : Ω → ℝ) (G : ℝ) : Set (FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section b.1.f id) / G) ≤ b.2)}

theorem weighted_majorant_family [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    MultiplicativeMajorantFamily (F.weighted_polynomial_size id G) (weighted_polynomial_majorants F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (fun _ : P ⊕ Z → Unit => (1 : ℚ)) id) / G) ≤ 1
    rw [projection_action_trivial, zero_div, Real.exp_zero]⟩
  mul a ha b hb := by
    refine ⟨mul_pos ha.1 hb.1, fun h => ?_⟩
    change FiniteModularCombinatorics.exists_bounded_integer_kernel_generators a.1.f b.1.f ≠ 0 at h
    have h1 : a.1.f ≠ 0 := fun e => h (funext fun z => by simp [FiniteModularCombinatorics.exists_bounded_integer_kernel_generators, e])
    have h2 : b.1.f ≠ 0 := fun e => h (funext fun z => by simp [FiniteModularCombinatorics.exists_bounded_integer_kernel_generators, e])
    change Real.exp (mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section (exists_bounded_integer_kernel_generators a.1.f b.1.f) id) / G) ≤ a.2 * b.2
    rw [projection_action_add F σ h1 h2, add_div, Real.exp_add]
    exact mul_le_mul (ha.2 h1) (hb.2 h2) (Real.exp_pos _).le ha.1.le
  pos b hb := hb.1
  le b hb f := by
    unfold MonotoneTensorFunctional.weighted_polynomial_size
    split_ifs with h0
    · exact hb.1.le
    have hW : b.1.f ≠ 0 := fun e => h0 (funext fun x => by simp [PadicComplexValuation.exists_alg_equiv_of_fixed_values, e])
    refine le_trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le)) (hb.2 hW)
    calc F.val (is_term_eval_section (PadicComplexValuation.exists_alg_equiv_of_fixed_values f b.1.f) id) = ∑ ω, w ω * F.val (is_term_eval_section (PadicComplexValuation.exists_alg_equiv_of_fixed_values f b.1.f) id) := by
          rw [← sum_mul, hw1, one_mul]
      _ ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ (is_term_eval_section b.1.f id) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (lifted_evaluation_value_le F f b.1.f (σ ω)) (hw ω)

omit [Fintype Z] [DecidableEq Z] in
theorem push_preserves_value {G : ℝ} (hG : 0 < G) (x : IsCompatibleSplitIndex P) :
    G * Real.log (F.weighted_polynomial_size id G (FiniteModularCombinatorics.first_factor_relation_of_product (push x.y x.T))) = F.val x := by
  have e : F.val (is_term_eval_section (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold MonotoneTensorFunctional.weighted_polynomial_size
  split_ifs with h
  · change push x.y x.T = 0 at h
    rw [Real.log_zero, mul_zero, ← e, h, F.zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne']; exact e

theorem exists_extension_le_projection_coloring [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x := by
  obtain ⟨s, hg, hs⟩ : ∃ s, F.g (id : P → P) ≤ s ∧ 0 < s :=
    ⟨_, le_add_of_nonneg_right zero_le_one, by linarith [F.g_nonneg_1 (id : P → P)]⟩
  obtain ⟨φ, h', hb, height_matrix_bound_of_local_estimates⟩ := (weighted_majorant_family F σ hw hw1 hs).exists_bounded_germ_functional (F.weighted_size_germ_bound id hg hs)
  obtain ⟨H, hH⟩ := MonotoneTensorFunctional.pushforward_factor_comparison h'
  refine ⟨H.eval_weighted_homogeneous_scale s hs.le, MonotoneTensorFunctional.ext (funext fun x => ?_), fun x => ?_⟩
  · show s * H.val _ = F.val x
    rw [hH]
    exact (congrArg (fun r => s * Real.log r) (height_matrix_bound_of_local_estimates (FiniteModularCombinatorics.first_factor_relation_of_product (push x.y x.T)))).trans
      (push_preserves_value F hs x)
  show s * H.val x ≤ _
  rw [hH x]
  by_cases hT : x.T = 0
  · have : push x.y x.T = 0 := funext fun z => by simp [push, hT]
    rw [this, h'.zero, Real.log_zero, mul_zero]
    exact projection_action_nonneg F σ hw x
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hT x.y)
  have h1 := h'.one_le_log_norm_discr_sum _ t ht
  have := hb (FiniteModularCombinatorics.first_factor_relation_of_product (push x.y x.T), Real.exp (mul_volume_ball_le_lintegral_of_circle_average F w σ x / s))
    ⟨Real.exp_pos _, fun _ => (congrArg (fun m => Real.exp (m / s)) (projection_coloring_push F σ x)).le⟩
  rw [← le_div_iff₀' hs, Real.log_le_iff_le_exp (by linarith)]
  exact this

end finite

structure TensorFunctionalClosure (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, MonotoneTensorFunctional Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : MonotoneTensorFunctional Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.exi_108 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z]
    (F : MonotoneTensorFunctional P) (σ : Ω → Z → P), 𝒞 F →
      ∃ G : MonotoneTensorFunctional (P ⊕ Z), 𝒞 G ∧ G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x

theorem TensorFunctionalClosure.weighted_sum_on_count_fibre [Nonempty P] {𝒞 : ∀ {Q : Type}, MonotoneTensorFunctional Q → Prop} (h𝒞 : TensorFunctionalClosure w 𝒞)
    (hF : 𝒞 F) (s : Finset (P ⊕ Z)) : ∃ G : MonotoneTensorFunctional (P ⊕ Z), 𝒞 G ∧
      (∀ x : IsCompatibleSplitIndex P, (∀ v, .inl (x.y v) ∈ s) → (G.exi_108 Sum.inl).val x = F.val x) ∧
      ∀ x : IsCompatibleSplitIndex (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x := by
  classical
  let ρ : P → Option s.toLeft := fun p => if h : .inl p ∈ s then some ⟨p, mem_toLeft.2 h⟩ else none
  let ι : Option s.toLeft ⊕ Ω × s.toRight → P :=
    Sum.elim (fun o => o.elim (Classical.arbitrary P) (·.1)) fun q => σ q.1 q.2.1
  let τ : P ⊕ Z → (Option s.toLeft ⊕ Ω × s.toRight) ⊕ s.toRight :=
    Sum.elim (fun p => .inl (.inl (ρ p)))
    fun z => if h : .inr z ∈ s then .inr ⟨z, mem_toRight.2 h⟩ else .inl (.inl none)
  obtain ⟨G, hG, h1, h2⟩ := h𝒞.ext (F.exi_108 ι) (fun ω z => .inr (ω, z)) (h𝒞.comap ι hF)
  refine ⟨G.exi_108 τ, h𝒞.comap τ hG, fun x hx => ?_, fun x hx => ?_⟩
  · refine (congrArg (fun K : MonotoneTensorFunctional _ => K.val {x with y := fun v => .inl (ρ (x.y v))}) h1).trans
      (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_))
    simp [ι, ρ, hx v]
  refine (h2 _).trans_eq (sum_congr rfl fun ω _ =>
    congrArg (w ω * ·) (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_)))
  have := hx v
  dsimp only [Function.comp_apply]
  generalize x.y v = u at this ⊢
  cases u <;> simp [ι, ρ, τ, this]

theorem eventually_contains_coordinates {Q : Type} (x : IsCompatibleSplitIndex Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  exact (eventually_ge_atTop (univ.image x.y)).mono fun s hs v =>
    hs (mem_image_of_mem _ (mem_univ v))

theorem TensorFunctionalClosure.exists_bounded_tensor_extension [Nonempty P] {𝒞 : ∀ {Q : Type}, MonotoneTensorFunctional Q → Prop} (h𝒞 : TensorFunctionalClosure w 𝒞)
    (hmem : 𝒞 F) : ∃ G : MonotoneTensorFunctional (P ⊕ Z), (∀ O, (∀ H : MonotoneTensorFunctional (P ⊕ Z), 𝒞 H → H.dist_le_of_observable_family_close O) → G.dist_le_of_observable_family_close O) ∧
      G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x := by
  choose IndependentResidueFamily hC hA hB using h𝒞.weighted_sum_on_count_fibre F σ hmem
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset (P ⊕ Z)))
  have exi_115 : ∀ x : IsCompatibleSplitIndex (P ⊕ Z), ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), ∀ v, x.y v ∈ s :=
    fun x => Ultrafilter.of_le _ (eventually_contains_coordinates x)
  obtain ⟨G, hG, hMod⟩ := MonotoneTensorFunctional.exists_pointwise_approximation 𝒰 IndependentResidueFamily fun p q =>
    ⟨_, (exi_115 (is_term_eval_section (finite_product_integrality (A := Bool) (univ : Finset (Fin 2))) ![p, q])).mono fun s hs =>
      div_le_div_of_nonneg_right (hB s _ hs) (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O hO => hMod O (.of_forall fun i => hO _ (hC i)), MonotoneTensorFunctional.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) ((exi_115 x).mono fun s hs => hB s x hs)⟩
  exact tendsto_nhds_unique (hG _)
    (tendsto_const_nhds.congr' ((exi_115 {x with y := Sum.inl ∘ x.y}).mono fun s hs =>
      (hA s x hs).symm))

theorem exists_tensor_extension_nonempty [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x :=
  let ⟨G, _, h⟩ := TensorFunctionalClosure.exists_bounded_tensor_extension (𝒞 := fun _ => True) F σ
    ⟨fun _ _ => trivial, fun F σ _ => (exists_extension_le_projection_coloring F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩ trivial
  ⟨G, h⟩

theorem exists_dominated_extension [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : MonotoneTensorFunctional (P ⊕ Z),
    (∀ O, F.dist_le_of_observable_family_close O → G.dist_le_of_observable_family_close O) ∧ G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x := by
  obtain ⟨h_loc_16306, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have key : ∀ (f g : P ⊕ Z → P) x, (F.exi_108 f).val x = (F.exi_108 g).val x :=
    fun f g x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)
  refine ⟨F.exi_108 (Sum.elim id (σ h_loc_16306)), fun O h => h.exi_108 _,
    MonotoneTensorFunctional.ext (funext fun x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)),
    fun x => ?_⟩
  rw [mul_volume_ball_le_lintegral_of_circle_average, ← one_mul ((F.exi_108 _).val x), ← hw1, sum_mul]
  exact (sum_congr rfl fun ω _ => congrArg (w ω * ·) (key _ _ x)).le

theorem exists_tensor_extension_empty [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.exi_108 Sum.inl = F ∧ ∀ x, G.val x ≤ mul_volume_ball_le_lintegral_of_circle_average F w σ x :=
  (exists_dominated_extension F σ hw1).imp fun _ h => h.2

end Ari_102.bombieri_lang_height_hypothesis
