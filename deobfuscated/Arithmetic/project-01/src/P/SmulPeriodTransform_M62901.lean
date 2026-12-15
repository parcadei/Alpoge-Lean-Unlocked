module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Filter

namespace exceptional_polynomial_height_bound

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem smul_period_transform (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • eve_101 τ q = eve_101 τ fun j => c * q j := by
  simp only [eve_101, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem period_map_neg (q : Fin g ⊕ Fin g → ℚ) : eve_101 τ (fun j => -q j) = -eve_101 τ q := by
  simp only [eve_101, ← Matrix.mulVec_neg]
  congr 1
  funext j
  simp

theorem flat_frame_neg {M : ℕ} {p : Fin g → ℂ} (h : FlatGradedFrame τ M p) : FlatGradedFrame τ M (-p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨-n, ?_⟩
  rw [← period_map_neg]
  congr 1
  funext j
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem flat_frame_sub_comm {M : ℕ} {p q : Fin g → ℂ} : FlatGradedFrame τ M (p - q) ↔ FlatGradedFrame τ M (q - p) :=
  ⟨fun h => neg_sub p q ▸ flat_frame_neg h, fun h => neg_sub q p ▸ flat_frame_neg h⟩

theorem flat_frame_smul_iff {c : ℕ} (hc : 0 < c) {p : Fin g → ℂ} : FlatGradedFrame τ c ((c : ℂ) • p) ↔ FlatGradedFrame τ 1 p := by
  have key : ∀ n : Fin g ⊕ Fin g → ℤ, (c : ℂ) • eve_101 τ (fun j => ((1 : ℕ) : ℚ) * n j) = eve_101 τ fun j => (c : ℚ) * n j :=
    fun n => by
      have := smul_period_transform (τ := τ) (c : ℚ) fun j => (n j : ℚ)
      simp only [Rat.cast_natCast] at this
      simpa only [Nat.cast_one, one_mul] using this
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, smul_right_injective (Fin g → ℂ) (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0) ?_⟩
    simp only
    rw [hn, key]
  · rintro ⟨n, rfl⟩
    exact ⟨n, key n⟩

end exceptional_polynomial_height_bound

open exceptional_polynomial_height_bound in
public theorem continuous_field_criterion : admissibility_bound_condition := by
  intro h_loc_22745 h_loc_5826 h_loc_19450 h_loc_8050 uniform_number_field_tuple_estimate h_loc_17295
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ J _ Λ G F g' R hR W T Ψ _ _ x' hT hG h_arg_1798 h_arg_9458 h_arg_8165 hx' h_arg_5689
  obtain ⟨-, -, h_arg_10508, -⟩ := h_loc_5826 g M hM τ hEven hAlg
  obtain ⟨hlo_107, h_loc_10555⟩ := h_loc_8050 g M hM τ hEven hAlg E x hx
  obtain ⟨h_le_3072, h_arg_13949⟩ := h_loc_8050 g' R hR W h_arg_9458 h_arg_8165 Ψ x' hx'
  haveI : Countable E := hlo_107
  haveI : Countable Ψ := h_le_3072
  have hlo_118 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  let T' : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ) := (R : ℂ) • T.toLinearMap
  have hT' : ∀ z, T' z = (R : ℂ) • T z := fun z => rfl
  have h_loc_14853 : ∀ j p, FlatGradedFrame τ M p → Λ j p := by
    rintro j p ⟨n, hn⟩
    have first_period_eq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine (hG j p).2 ⟨fun k => M * M * n k, ?_, ?_⟩
    · rw [hn]
      congr 1
      funext k
      push_cast
      field_simp
    · have h0 : (fun k => (((M * M * n k : ℤ)) : ZMod (M ^ 2))) = 0 := by
        funext k
        have : ((M ^ 2 : ℕ) : ZMod (M ^ 2)) = 0 := ZMod.natCast_self _
        rw [Pi.zero_apply]
        push_cast at this ⊢
        rw [← sq, this, zero_mul]
      rw [h0]
      exact zero_mem _
  have h_loc_11217 : ∀ z : J → Fin g → ℂ, (∀ j, FlatGradedFrame τ M (z j)) → FlatGradedFrame W R (T' z) := fun z hz => by
    rw [hT']
    exact (flat_frame_smul_iff hR).2 ((h_arg_5689 z).2 fun j => h_loc_14853 j _ (hz j))
  let e : (J → Fin g → ℂ) ≃ₜ (Unit → Fin g' → ℂ) :=
    (T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.smulOfNeZero (R : ℂ) hlo_118)).trans
      (Homeomorph.funUnique Unit (Fin g' → ℂ)).symm
  have he : ∀ z, e z () = T' z := fun z => rfl
  have hgen : ∀ᶠ z in residual (J → Fin g → ℂ), (∃ ev : J → E →ₐ[base_field] ℂ, (∀ j, BoundedPowerSeriesSum τ x (z j) (ev j)) ∧
      independent_embedding_ranges (E := fun _ => E) ev) ∧ ∃ eval_sum_eq_zero_map : Ψ →ₐ[base_field] ℂ, BoundedPowerSeriesSum W x' (T' z) eval_sum_eq_zero_map := by
    refine (h_loc_10555 J).and ?_
    have hW' := h_arg_13949 Unit
    rw [← e.residual_map_eq] at hW'
    exact (Filter.eventually_map.1 hW').mono fun z ⟨ev, wed_100, _⟩ => ⟨ev (), he z ▸ wed_100 ()⟩
  obtain ⟨z, ⟨ev, wed_100, hind⟩, eval_sum_eq_zero_map, hv'⟩ := (dense_of_mem_residual hgen).nonempty
  have hinj : Function.Injective eval_sum_eq_zero_map := (eval_sum_eq_zero_map : Ψ →+* ℂ).injective
  have key : ∀ σ : ℂ ≃ₐ[base_field] ℂ, (∀ y, σ (eval_sum_eq_zero_map y) = eval_sum_eq_zero_map y) ↔ ∀ j (f : F j), σ (ev j f) = ev j f := by
    intro σ
    choose w hw using fun j => h_arg_10508 σ (z j)
    have h_loc_11255 : TranslatedFrame W R σ (T' z) (T' w) := h_loc_19450 g M hM τ hEven hAlg g' R W J T' hR h_arg_9458 h_arg_8165 h_loc_11217 σ z w hw
    obtain ⟨-, h_cont_63, hvp, -⟩ := uniform_number_field_tuple_estimate g' R hR W h_arg_9458 h_arg_8165 Ψ x' hx' (T' z) eval_sum_eq_zero_map hv'
    have hq : BoundedPowerSeriesSum W x' (T' w) ((σ : ℂ →ₐ[base_field] ℂ).comp eval_sum_eq_zero_map) := (h_cont_63 σ (T' w)).1 h_loc_11255
    have h1 : (∀ y, σ (eval_sum_eq_zero_map y) = eval_sum_eq_zero_map y) ↔ FlatGradedFrame W R (T' w - T' z) := by
      constructor
      · intro h
        have hc : (σ : ℂ →ₐ[base_field] ℂ).comp eval_sum_eq_zero_map = eval_sum_eq_zero_map := AlgHom.ext h
        rw [hc] at hq
        exact flat_frame_sub_comm.1 ((hvp (T' w)).1 hq)
      · intro h y
        have hq' : BoundedPowerSeriesSum W x' (T' w) eval_sum_eq_zero_map := (hvp (T' w)).2 (flat_frame_sub_comm.1 h)
        obtain ⟨huniq, -⟩ := uniform_number_field_tuple_estimate g' R hR W h_arg_9458 h_arg_8165 Ψ x' hx' (T' w) eval_sum_eq_zero_map hq'
        exact AlgHom.congr_fun (huniq _ hq) y
    have h2 : FlatGradedFrame W R (T' w - T' z) ↔ ∀ j, Λ j (w j - z j) := by
      rw [← map_sub, hT', flat_frame_smul_iff hR, h_arg_5689]
      rfl
    refine h1.trans (h2.trans (forall_congr' fun j => ?_))
    refine (h_loc_17295 g M hM τ hEven hAlg E x hx Θ (Λ j) (G j) (z j) (ev j) σ (w j) hT (hG j) (wed_100 j) (hw j)).symm.trans ?_
    constructor
    · intro h f
      exact h f ((h_arg_1798 j f).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (h_arg_1798 j y).2 hy
      exact h f
  have combine_arithmetic_bounds : ∀ j (f : F j), ev j f ∈ eval_sum_eq_zero_map.range := fun j f =>
    (h_loc_22745 Ψ eval_sum_eq_zero_map).1 (ev j f) fun σ hσ => (key σ).1 hσ j f
  let i : ∀ j, F j →ₐ[base_field] Ψ := fun j =>
    (AlgEquiv.ofInjective eval_sum_eq_zero_map hinj).symm.toAlgHom.comp (((ev j).comp (F j).val).codRestrict eval_sum_eq_zero_map.range (combine_arithmetic_bounds j))
  have hi : ∀ j f, eval_sum_eq_zero_map (i j f) = ev j f := fun j f => by
    rw [← AlgEquiv.ofInjective_apply eval_sum_eq_zero_map hinj (i j f)]
    show ((AlgEquiv.ofInjective eval_sum_eq_zero_map hinj) ((AlgEquiv.ofInjective eval_sum_eq_zero_map hinj).symm ⟨ev j f, combine_arithmetic_bounds j f⟩) : ℂ) = ev j f
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨i, ?_, ?_⟩
  · intro j n y hy
    have h_loc_18099 : LinearIndependent base_field ((F j).val.toLinearMap ∘ y) :=
      hy.map' _ (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have hE := hind j n _ h_loc_18099
    rw [linearIndependent_iff'] at hE ⊢
    intro s c hs k hk
    have hmem : ∀ b ∈ IntermediateField.adjoin base_field (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j')),
        eval_sum_eq_zero_map b ∈ IntermediateField.adjoin base_field (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) := by
      intro b hb
      have hb' : eval_sum_eq_zero_map b ∈ (IntermediateField.adjoin base_field (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))).map eval_sum_eq_zero_map :=
        ⟨b, hb, rfl⟩
      rw [IntermediateField.adjoin_map] at hb'
      refine IntermediateField.adjoin.mono _ _ _ ?_ hb'
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_range] at ha ⊢
      obtain ⟨j', hj', f, rfl⟩ := ha
      exact ⟨j', hj', f, (hi j' f).symm⟩
    have := hE s (fun k => ⟨eval_sum_eq_zero_map (c k), hmem _ (c k).2⟩) (by
      have h := congrArg eval_sum_eq_zero_map hs
      simp only [map_sum, map_zero, Function.comp_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Function.comp_apply, Algebra.smul_def, map_mul, hi]
      rfl) k hk
    have h0 := congrArg Subtype.val this
    exact Subtype.ext (hinj (by simpa using h0))
  · refine eq_top_iff.2 fun a _ => ?_
    set Φ := IntermediateField.adjoin base_field (⋃ j, Set.range (i j))
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (h_loc_22745 Φ (eval_sum_eq_zero_map.comp Φ.val)).1 (eval_sum_eq_zero_map a) fun σ h_loc_5656 => by
      have hfix : ∀ j (f : F j), σ (ev j f) = ev j f := fun j f => by
        have := h_loc_5656 ⟨i j f, IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, f, rfl⟩)⟩
        simpa only [AlgHom.comp_apply, IntermediateField.val_mk, hi] using this
      exact (key σ).2 hfix a
    have : (φ : Ψ) = a := hinj hφ
    exact this ▸ φ.2

end w_arith.AbelianHeights_1.Dual
