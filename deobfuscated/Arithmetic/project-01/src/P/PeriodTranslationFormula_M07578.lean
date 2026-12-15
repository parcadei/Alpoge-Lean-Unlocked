module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.IntegralIntegerConditionHolds_M28082

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Filter AlgebraicGeometry

namespace dedekind_ideal_condition_25

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem smul_period_transform (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • eve_101 τ q = eve_101 τ fun j => c * q j := by
  simp only [eve_101, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem period_translation_formula (q q' : Fin g ⊕ Fin g → ℚ) : eve_101 τ (fun j => q j + q' j) = eve_101 τ q + eve_101 τ q' := by
  simp only [eve_101, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

theorem flat_graded_frame_add {M : ℕ} {p p' : Fin g → ℂ} (h : FlatGradedFrame τ M p) (h' : FlatGradedFrame τ M p') :
    FlatGradedFrame τ M (p + p') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  refine ⟨n + n', ?_⟩
  rw [← period_translation_formula]
  congr 1
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

theorem flat_graded_frame_of_dvd {m M : ℕ} (hmM : m ∣ M) {p : Fin g → ℂ} (h : FlatGradedFrame τ M p) : FlatGradedFrame τ m p := by
  obtain ⟨k, rfl⟩ := hmM
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => k * n j, ?_⟩
  congr 1
  funext j
  push_cast
  ring

theorem flat_graded_frame_four_smul {M : ℕ} {p : Fin g → ℂ} (h : FlatGradedFrame τ M p) : FlatGradedFrame τ 4 ((4 : ℂ) • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => M * n j, ?_⟩
  have := smul_period_transform (τ := τ) 4 fun j => (M : ℚ) * n j
  push_cast at this ⊢
  rw [this]

theorem flat_graded_frame_nat_smul (m : ℕ) {p : Fin g → ℂ} (h : FlatGradedFrame τ 1 p) : FlatGradedFrame τ m (m • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  have := smul_period_transform (τ := τ) (m : ℚ) fun j => ((1 : ℕ) : ℚ) * n j
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

theorem flat_graded_frame_of_four_smul_sub {w w' : Fin g → ℂ} (h : FlatGradedFrame τ 4 ((4 : ℂ) • w - (4 : ℂ) • w')) :
    FlatGradedFrame τ 1 (w - w') := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, smul_right_injective (Fin g → ℂ) (by norm_num : (4 : ℂ) ≠ 0) ?_⟩
  have := smul_period_transform (τ := τ) 4 fun j => ((1 : ℕ) : ℚ) * n j
  simp only
  rw [smul_sub, hn]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

variable [Algebra base_field ℂ]

theorem translated_frame_unique {M : ℕ} (eva_108 : ∀ z, the_102 M τ z ≠ 0)
    (hper : ∀ z w, (∃ κ : ℂ, the_102 M τ z = κ • the_102 M τ w) ↔ FlatGradedFrame τ M (z - w))
    {σ : ℂ ≃ₐ[base_field] ℂ} {z w w' : Fin g → ℂ} (h : TranslatedFrame τ M σ z w) (h' : TranslatedFrame τ M σ z w') :
    FlatGradedFrame τ M (w - w') := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨κ', hκ'⟩ := h'
  have h_loc_8506 : κ ≠ 0 := by
    rintro rfl
    apply eva_108 z
    funext c
    have := congrFun hκ c
    simp only [zero_smul, Pi.zero_apply] at this
    exact (map_eq_zero_iff σ σ.injective).1 this
  refine (hper w w').1 ⟨κ⁻¹ * κ', ?_⟩
  rw [mul_smul, ← hκ', hκ, smul_smul, inv_mul_cancel₀ h_loc_8506, one_smul]

theorem theta_level_descent {M : ℕ} {K : Type} [Field K] {A : AbelianVariety_1 K} {a : K →+* base_field} {m : ℕ}
    {u : (Fin g → ℂ) →+ A.poi_100 ((algebraMap base_field ℂ).comp a)} (hU : PeriodKernelBounds A a τ m u) (hm : 0 < m)
    (hmM : m ∣ M) (h_arg_11383 : ∀ z, the_102 M τ z ≠ 0)
    (h_arg_9154 : ∀ z w, (∃ κ : ℂ, the_102 M τ z = κ • the_102 M τ w) ↔ FlatGradedFrame τ M (z - w))
    (h_arg_576 : ∀ z, the_102 4 τ z ≠ 0)
    (h_arg_9339 : ∀ z w, (∃ κ : ℂ, the_102 4 τ z = κ • the_102 4 τ w) ↔ FlatGradedFrame τ 4 (z - w))
    (σ : ℂ ≃ₐ[base_field] ℂ) (h_loc_6271 : ∀ z, ∃ w, TranslatedFrame τ M σ z w)
    (hsum : ∀ z₁ z₂ w₁ w₂, TranslatedFrame τ M σ z₁ w₁ → TranslatedFrame τ M σ z₂ w₂ → TranslatedFrame τ M σ (z₁ + z₂) (w₁ + w₂))
    (h_loc_2432 : ∀ z w, TranslatedFrame τ M σ z w → TranslatedFrame τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w))
    (h : (σ : ℂ →+* ℂ).comp ((algebraMap base_field ℂ).comp a) = (algebraMap base_field ℂ).comp a)
    {z w : Fin g → ℂ} (hzw : TranslatedFrame τ M σ z w) : A.map_points (σ : ℂ →+* ℂ) h (u z) = u w := by
  choose W hW using h_loc_6271
  have h_loc_5765 : ∀ p, FlatGradedFrame τ m p → u p = 0 := hU.high
  have h_loc_18091 : ∀ z w, TranslatedFrame τ M σ z w → u w = u (W z) := fun z w h' => by
    rw [← sub_eq_zero, ← map_sub]
    exact h_loc_5765 _ (flat_graded_frame_of_dvd hmM (translated_frame_unique h_arg_11383 h_arg_9154 h' (hW z)))
  let D : (Fin g → ℂ) →+ A.poi_100 ((algebraMap base_field ℂ).comp a) :=
    AddMonoidHom.mk' (fun z => A.map_points (σ : ℂ →+* ℂ) h (u z) - u (W z)) fun z₁ z₂ => by
      simp only [map_add]
      rw [← h_loc_18091 _ _ (hsum _ _ _ _ (hW z₁) (hW z₂)), map_add]
      abel
  have hD : ∀ z, m • D z = 0 := fun z => by
    obtain ⟨w', hw', h4⟩ := hU.mat_109 σ h z
    have hp : FlatGradedFrame τ 1 (w' - W z) :=
      flat_graded_frame_of_four_smul_sub (translated_frame_unique h_arg_576 h_arg_9339 h4 (h_loc_2432 _ _ (hW z)))
    show m • (A.map_points (σ : ℂ →+* ℂ) h (u z) - u (W z)) = 0
    rw [hw', ← map_sub, ← map_nsmul]
    exact h_loc_5765 _ (flat_graded_frame_nat_smul m hp)
  have hD0 : D z = 0 := by
    have hz : z = m • ((m : ℂ)⁻¹ • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hz, map_nsmul]
    exact hD _
  have : A.map_points (σ : ℂ →+* ℂ) h (u z) - u (W z) = 0 := hD0
  rw [sub_eq_zero] at this
  rw [this, h_loc_18091 z w hzw]

end dedekind_ideal_condition_25

open dedekind_ideal_condition_25 in
public theorem core_arithmetic_result : core_arithmetic_condition_1 := by
  intro h_loc_22745 h_loc_5826 h_loc_19450 h_loc_8050 h_arg_13438 h_loc_17295 h_loc_22416 h_arg_21
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ K _ _ A a m u G F _ _ j hT hU hmM hG h_arg_1798
  obtain ⟨h_arg_11383, h_arg_9154, h_arg_10508, -⟩ := h_loc_5826 g M hM τ hEven hAlg
  obtain ⟨h_arg_576, h_arg_9339, -⟩ := h_loc_5826 g 4 (by norm_num) τ ⟨2, rfl⟩ hAlg
  obtain ⟨hlo_107, h_loc_10555⟩ := h_loc_8050 g M hM τ hEven hAlg E x hx
  obtain ⟨h_loc_24491, -, hψ⟩ := h_loc_22416 K A ((algebraMap base_field ℂ).comp a)
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmM hM
  have hsum : ∀ σ z₁ z₂ w₁ w₂, TranslatedFrame τ M σ z₁ w₁ → TranslatedFrame τ M σ z₂ w₂ → TranslatedFrame τ M σ (z₁ + z₂) (w₁ + w₂) := by
    intro σ z₁ z₂ w₁ w₂ h₁ h₂
    let T : (Bool → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => v false + v true
        map_add' := fun v v' => by simp only [Pi.add_apply]; abel
        map_smul' := fun c v => by simp only [Pi.smul_apply, smul_add, RingHom.id_apply] }
    exact h_loc_19450 g M hM τ hEven hAlg g M τ Bool T hM hEven hAlg
      (fun v wed_100 => flat_graded_frame_add (wed_100 false) (wed_100 true)) σ (fun b => bif b then z₂ else z₁)
      (fun b => bif b then w₂ else w₁) (fun b => by cases b; exacts [h₁, h₂])
  have h_loc_2432 : ∀ σ z w, TranslatedFrame τ M σ z w → TranslatedFrame τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w) := by
    intro σ z w h
    let T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => (4 : ℂ) • v ()
        map_add' := fun v v' => smul_add _ _ _
        map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _ }
    exact h_loc_19450 g M hM τ hEven hAlg g 4 τ Unit T (by norm_num) ⟨2, rfl⟩ hAlg
      (fun v wed_100 => flat_graded_frame_four_smul (wed_100 ())) σ (fun _ => z) (fun _ => w) (fun _ => h)
  have hσ : ∀ σ : ℂ ≃ₐ[base_field] ℂ, (σ : ℂ →+* ℂ).comp ((algebraMap base_field ℂ).comp a) = (algebraMap base_field ℂ).comp a :=
    fun σ => RingHom.ext fun c => by simp
  have hgen : ∀ᶠ z in residual (Fin g → ℂ), (∃ ev : E →ₐ[base_field] ℂ, BoundedPowerSeriesSum τ x z ev) ∧
      ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O := by
    refine Filter.Eventually.and ?_ ?_
    · rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
      exact Filter.eventually_map.2 ((h_loc_10555 Unit).mono fun z ⟨ev, wed_100, _⟩ => ⟨ev (), wed_100 ()⟩)
    · haveI := h_loc_24491
      refine eventually_countable_forall.2 fun O => ?_
      by_cases hO : Nonempty O
      · exact (hU.dense O hO).mono fun z hz _ => hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hO
  obtain ⟨z, ⟨ev, wed_100⟩, hd⟩ := (dense_of_mem_residual hgen).nonempty
  obtain ⟨h_loc_16503, h_arg_14806, h_loc_20390⟩ := hψ (u z) hd
  let e : F →ₐ[base_field] ℂ := ev.comp j
  have hinj : Function.Injective e := (e : F →+* ℂ).injective
  haveI : Countable E := hlo_107
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have key : ∀ σ : ℂ ≃ₐ[base_field] ℂ, (σ : ℂ →+* ℂ).comp h_loc_16503 = h_loc_16503 ↔ ∀ f, σ (e f) = e f := fun σ => by
    obtain ⟨w, hw⟩ := h_arg_10508 σ z
    have is_unit_of_matrix_base_change := theta_level_descent hU hm hmM h_arg_11383 h_arg_9154 h_arg_576 h_arg_9339 σ (h_arg_10508 σ) (hsum σ) (h_loc_2432 σ) (hσ σ) hw
    have h1 : (σ : ℂ →+* ℂ).comp h_loc_16503 = h_loc_16503 ↔ w - z ∈ u.ker := by
      rw [← h_loc_20390 (σ : ℂ →+* ℂ) (hσ σ), is_unit_of_matrix_base_change, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine h1.trans ((h_loc_17295 g M hM τ hEven hAlg E x hx Θ (· ∈ u.ker) G z ev σ w hT hG wed_100 hw).symm.trans ?_)
    constructor
    · intro h f
      exact h (j f) ((h_arg_1798 (j f)).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (h_arg_1798 y).2 hy
      exact h f
  have hrange : ∀ y, h_loc_16503 y ∈ e.range := fun y =>
    (AlgHom.mem_range e).2 ((h_loc_22745 F e).1 (h_loc_16503 y) fun σ h_loc_48 => RingHom.congr_fun ((key σ).2 h_loc_48) y)
  let ψ : A.coordinate_field_of_two_families →+* F :=
    (AlgEquiv.ofInjective e hinj).symm.toAlgHom.toRingHom.comp (h_loc_16503.codRestrict e.range hrange)
  have he : ∀ y, e (ψ y) = h_loc_16503 y := fun y => by
    rw [← AlgEquiv.ofInjective_apply e hinj (ψ y)]
    show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨h_loc_16503 y, hrange y⟩) : ℂ) = h_loc_16503 y
    rw [AlgEquiv.apply_symm_apply]
  have hcomp : ψ.comp (algebraMap K A.coordinate_field_of_two_families) = (algebraMap base_field F).comp a := by
    ext c
    apply hinj
    change e (ψ (algebraMap K A.coordinate_field_of_two_families c)) = e (algebraMap base_field F (a c))
    rw [he, AlgHom.commutes]
    exact RingHom.congr_fun h_arg_14806 c
  have hadj : IntermediateField.adjoin base_field (Set.range ψ) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    set Φ := IntermediateField.adjoin base_field (Set.range ψ)
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (h_loc_22745 Φ (e.comp Φ.val)).1 (e f) fun σ h_loc_5656 => by
      have hfix : (σ : ℂ →+* ℂ).comp h_loc_16503 = h_loc_16503 := RingHom.ext fun y => by
        have := h_loc_5656 ⟨ψ y, IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩⟩
        simp only [AlgHom.comp_apply, IntermediateField.val_mk, he] at this
        exact this
      exact (key σ).1 hfix f
    have : (φ : F) = f := hinj hφ
    exact this ▸ φ.2
  exact ⟨ψ, h_arg_21 K A.coordinate_field_of_two_families F a ψ (fun y hy => w_arith.AbelianHeights_1.integral_integer_condition_holds K A y hy) hcomp hadj⟩

end w_arith.AbelianHeights_1.Dual
