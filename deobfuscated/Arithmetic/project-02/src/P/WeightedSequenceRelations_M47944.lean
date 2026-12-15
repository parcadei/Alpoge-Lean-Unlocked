import P.EffectiveForm_M40759

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.DifferentialIntegration.differential_continuity_condition_2.PolynomialContinuity
open w_arith.PolynomialLinearAlgebra_1
open w_arith.Hyperbolic_1 (Space_1)

abbrev WeightedSequenceRelations (d : ℕ) : Type := {p : Fin d × Fin d // p.1 ≠ p.2}

abbrev OrderedRootData (d m : ℕ) : Type := {w : Space_1 d × (WeightedSequenceRelations d → ℂ) // ∀ p, w.2 p ^ m = w.1 p.1.1 - w.1 p.1.2}

theorem card_complex_nth_roots {m : ℕ} (hm : 0 < m) {a : ℂ} (ha : a ≠ 0) : Nat.card {z : ℂ // z ^ m = a} = m := by
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_pow_nat_eq a hm
  have h_ne_zero_523 : z₀ ≠ 0 := by rintro rfl; exact ha (by rw [← hz₀, zero_pow hm.ne'])
  have e : {ζ : ℂ // ζ ∈ Polynomial.nthRootsFinset m (1 : ℂ)} ≃ {z : ℂ // z ^ m = a} :=
    { toFun := fun ζ => ⟨ζ.1 * z₀, by rw [mul_pow, (Polynomial.mem_nthRootsFinset hm 1).1 ζ.2, one_mul, hz₀]⟩
      invFun := fun z => ⟨z.1 / z₀, (Polynomial.mem_nthRootsFinset hm 1).2 (by rw [div_pow, z.2, hz₀, div_self ha])⟩
      left_inv := fun ζ => Subtype.ext (mul_div_cancel_right₀ _ h_ne_zero_523)
      right_inv := fun z => Subtype.ext (div_mul_cancel₀ _ h_ne_zero_523) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    (Complex.isPrimitiveRoot_exp m hm.ne').card_nthRootsFinset]

theorem ordered_root_fiber_cardinality (d m : ℕ) (hm : 0 < m) (y : Space_1 d) (hy : Function.Injective y) :
    ((fun w : OrderedRootData d m => w.1.1) ⁻¹' {y}).encard = (m ^ Fintype.card (WeightedSequenceRelations d) : ℕ) := by
  have eva_108 : ∀ p : WeightedSequenceRelations d, y p.1.1 - y p.1.2 ≠ 0 := fun p => sub_ne_zero.2 (hy.ne p.2)
  let e : ((fun w : OrderedRootData d m => w.1.1) ⁻¹' {y}) ≃ ∀ p : WeightedSequenceRelations d, {z : ℂ // z ^ m = y p.1.1 - y p.1.2} :=
    { toFun := fun w p => ⟨w.1.1.2 p, by
        have h := w.1.2 p
        rwa [show w.1.1.1 = y from w.2] at h⟩
      invFun := fun ρ => ⟨⟨(y, fun p => (ρ p).1), fun p => (ρ p).2⟩, rfl⟩
      left_inv := fun w => by
        obtain ⟨⟨⟨c, ρ⟩, h⟩, hc⟩ := w
        have hc' : c = y := hc
        subst hc'
        rfl
      right_inv := fun ρ => rfl }
  have hcard : Nat.card ((fun w : OrderedRootData d m => w.1.1) ⁻¹' {y}) = m ^ Fintype.card (WeightedSequenceRelations d) := by
    rw [Nat.card_congr e, Nat.card_pi]
    simp [card_complex_nth_roots hm (eva_108 _)]
  have hfin : ((fun w : OrderedRootData d m => w.1.1) ⁻¹' {y}).Finite := by
    have : Finite ((fun w : OrderedRootData d m => w.1.1) ⁻¹' {y}) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hm _).ne')
    exact Set.toFinite _
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq, hcard]

theorem ordered_roots_cover_injective_locus (d m : ℕ) (hm : 0 < m) :
    IsCoveringMapOn (fun w : OrderedRootData d m => w.1.1) {y | Function.Injective y} := by
  intro c₀ hc₀
  have h_ne_188 : ∀ p : WeightedSequenceRelations d, c₀ p.1.1 - c₀ p.1.2 ≠ 0 := fun p => sub_ne_zero.2 (hc₀.ne p.2)
  have hfin : ((fun w : OrderedRootData d m => w.1.1) ⁻¹' {c₀}).Finite :=
    Set.finite_of_encard_eq_coe (ordered_root_fiber_cardinality d m hm c₀ hc₀)
  have : Finite ((fun w : OrderedRootData d m => w.1.1) ⁻¹' {c₀}) := hfin.to_subtype
  let r : WeightedSequenceRelations d → Space_1 d → ℂ := fun p c => (c p.1.1 - c p.1.2) / (c₀ p.1.1 - c₀ p.1.2)
  let U : Set (Space_1 d) := {c | ∀ p, ‖r p c - 1‖ < 1}
  have hr : ∀ p, Continuous (r p) := fun p =>
    ((continuous_apply p.1.1).sub (continuous_apply p.1.2)).div_const _
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_lt ((hr p).sub continuous_const).norm continuous_const
  have h_mem_2032 : c₀ ∈ U := fun p => by simp [r, div_self (h_ne_188 p)]
  have h_mem_787 : ∀ c ∈ U, ∀ p, r p c ∈ Complex.slitPlane := fun c hc p => by
    have h1 := (Complex.abs_re_le_norm (r p c - 1)).trans_lt (hc p)
    rw [Complex.sub_re, Complex.one_re] at h1
    exact Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [(abs_lt.1 h1).1]))
  have h_loc_10698 : ∀ c ∈ U, ∀ p, r p c ≠ 0 := fun c hc p => Complex.slitPlane_ne_zero (h_mem_787 c hc p)
  have hsub : ∀ c ∈ U, ∀ p : WeightedSequenceRelations d, c p.1.1 - c p.1.2 ≠ 0 := fun c hc p h =>
    h_loc_10698 c hc p (by simp only [r, h, zero_div])
  let b : WeightedSequenceRelations d → Space_1 d → ℂ := fun p c => Complex.exp (Complex.log (r p c) / m)
  have h_mem_555 : ∀ c ∈ U, ∀ p, b p c ^ m = r p c := fun c hc p => by
    simp only [b]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hm.ne'), Complex.exp_log (h_loc_10698 c hc p)]
  have hne_101 : ∀ p c, b p c ≠ 0 := fun p c => Complex.exp_ne_zero _
  have h_cont_79 : ∀ p, ContinuousOn (b p) U := fun p => by
    have h : ContinuousOn (fun c => Complex.log (r p c)) U := fun c hc =>
      ((hr p).continuousAt.clog (h_mem_787 c hc p)).continuousWithinAt
    exact (h.div_const _).cexp
  have hq : Continuous (fun w : OrderedRootData d m => w.1.1) := continuous_fst.comp continuous_subtype_val
  have wed_100 : Continuous (fun w : (fun w : OrderedRootData d m => w.1.1) ⁻¹' U => w.1.1.1) := hq.comp continuous_subtype_val
  have hρ : ∀ p, Continuous (fun w : (fun w : OrderedRootData d m => w.1.1) ⁻¹' U => w.1.1.2 p) := fun p =>
    (continuous_apply p).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hbv : ∀ p, Continuous (fun w : (fun w : OrderedRootData d m => w.1.1) ⁻¹' U => b p w.1.1.1) := fun p =>
    (h_cont_79 p).comp_continuous wed_100 fun w => w.2
  have hx1 : Continuous (fun x : U × (fun w : OrderedRootData d m => w.1.1) ⁻¹' {c₀} => x.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hx2 : ∀ p, Continuous (fun x : U × (fun w : OrderedRootData d m => w.1.1) ⁻¹' {c₀} => x.2.1.1.2 p) := fun p =>
    (continuous_apply p).comp (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))
  have hbx : ∀ p, Continuous (fun x : U × (fun w : OrderedRootData d m => w.1.1) ⁻¹' {c₀} => b p x.1.1) := fun p =>
    (h_cont_79 p).comp_continuous hx1 fun x => x.1.2
  let toF : (fun w : OrderedRootData d m => w.1.1) ⁻¹' U → U × (fun w : OrderedRootData d m => w.1.1) ⁻¹' {c₀} := fun w =>
    (⟨w.1.1.1, w.2⟩, ⟨⟨(c₀, fun p => w.1.1.2 p / b p w.1.1.1), fun p => by
      rw [div_pow, w.1.2 p, h_mem_555 _ w.2 p]
      exact div_div_cancel₀ (hsub _ w.2 p)⟩, rfl⟩)
  let definable_matrix_inverse_condition : U × (fun w : OrderedRootData d m => w.1.1) ⁻¹' {c₀} → (fun w : OrderedRootData d m => w.1.1) ⁻¹' U := fun x =>
    ⟨⟨(x.1.1, fun p => x.2.1.1.2 p * b p x.1.1), fun p => by
      rw [mul_pow, x.2.1.2 p, h_mem_555 _ x.1.2 p, show x.2.1.1.1 = c₀ from x.2.2, mul_comm]
      exact div_mul_cancel₀ _ (h_ne_188 p)⟩, x.1.2⟩
  refine ⟨inferInstance, U, h_mem_2032, hU, hU.preimage hq,
    { toFun := toF, invFun := definable_matrix_inverse_condition, left_inv := ?_, right_inv := ?_, continuous_toFun := ?_,
      continuous_invFun := ?_ }, fun w => rfl⟩
  · intro w
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun p => div_mul_cancel₀ _ (hne_101 p _))))
  · intro x
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))
    · exact (show x.2.1.1.1 = c₀ from x.2.2).symm
    · exact funext fun p => mul_div_cancel_right₀ _ (hne_101 p _)
  · exact (wed_100.subtype_mk _).prodMk (((continuous_const.prodMk
      (continuous_pi fun p => (hρ p).div (hbv p) fun w => hne_101 p _)).subtype_mk _).subtype_mk _)
  · exact (((hx1.prodMk (continuous_pi fun p => (hx2 p).mul (hbx p))).subtype_mk _).subtype_mk _)

def graded_cover_space (d m : ℕ) (hm : 0 < m) : GradedTopologicalSpace d where
  E := OrderedRootData d m
  q w := w.1.1
  deg := m ^ Fintype.card (WeightedSequenceRelations d)
  deg_pos := pow_pos hm _
  covering := ordered_roots_cover_injective_locus d m hm
  card := ordered_root_fiber_cardinality d m hm

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.DifferentialIntegration.differential_continuity_condition_2.PolynomialContinuity
