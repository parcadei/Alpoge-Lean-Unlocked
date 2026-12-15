module
public import P.ValueDerivationAdd_M94844

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_local_valuation_condition
open Module

variable {E L : Type} [Field E] [Field L] [Algebra E L] {g : ℕ} (w : Derivation E L L →ₗ[L] (Fin g → L))

theorem exists_derivation_of_swapped_action (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u : Derivation E L L} (hs : ∃ s : Derivation E L L, (fun i => D (w u i)) = w s) :
    ∃ s : Derivation E L L, (fun i => u (w D i)) = w s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun i => ?_⟩
  have h1 := hC D u i
  have h2 : D (w u i) = w s i := congrFun hs i
  rw [map_sub, Pi.sub_apply, ← h1, ← h2]
  ring

theorem derivation_stability_iff (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D : Derivation E L L} :
    derivation_coordinate_condition_1 (⇑w) D ↔ ∀ t : Derivation E L L, ∃ s : Derivation E L L, (fun i => t (w D i)) = w s :=
  ⟨fun hD t => exists_derivation_of_swapped_action w hC (hD t), fun hD u => exists_derivation_of_swapped_action w hC (hD u)⟩

theorem derivation_coordinate_condition_derivative (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u s : Derivation E L L} (hD : derivation_coordinate_condition_1 (⇑w) D) (hu : derivation_coordinate_condition_1 (⇑w) u)
    (hs : (fun i => D (w u i)) = w s) : derivation_coordinate_condition_1 (⇑w) s := by
  rw [derivation_stability_iff w hC] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨mul_vec_eq_zero_of_det_ne_zero, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + mul_vec_eq_zero_of_det_ne_zero, funext fun i => ?_⟩
  have e1 : t (w u i) = w s1 i := congrFun h1 i
  have e2 : D (w s1 i) = w s2 i := congrFun h2 i
  have spe_100 : ⁅t, D⁆ (w u i) = w mul_vec_eq_zero_of_det_ne_zero i := congrFun h3 i
  have eval_sum_smul_basis : D (w u i) = w s i := congrFun hs i
  rw [map_add, Pi.add_apply, ← eval_sum_smul_basis, ← e2, ← e1, ← spe_100, Derivation.commutator_apply]
  ring

def closed_chart_derivations : Submodule L (Derivation E L L) where
  carrier := {D | derivation_coordinate_condition_1 (⇑w) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun i => by simp [← congrFun hs i, ← congrFun hs' i]⟩
  zero_mem' u := ⟨0, funext fun i => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun i => by simp [← congrFun hs i]⟩

theorem relative_derivation_span_criterion [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (h_loc_24907 : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0)
    (C : IntermediateField E L) (hN : ∀ D : Derivation E L L, derivation_coordinate_condition_1 (⇑w) D ↔ ∀ f ∈ C, D f = 0)
    (h_le_3171 : ∀ f, (∀ D : Derivation E L L, derivation_coordinate_condition_1 (⇑w) D → D f = 0) → f ∈ C) :
    derivation_image_spanned_over_base (⇑w) (derivation_coordinate_condition_1 (⇑w)) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Submodule L (Fin g → L), W = (closed_chart_derivations w).map w := ⟨_, rfl⟩
  have h_iff_27 : ∀ x, x ∈ W ↔ ∃ D : Derivation E L L, derivation_coordinate_condition_1 (⇑w) D ∧ w D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E L L, derivation_coordinate_condition_1 (⇑w) D → ∀ x ∈ W, (fun i => D (x i)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (h_iff_27 x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (h_iff_27 _).2 ⟨s, derivation_coordinate_condition_derivative w hC hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, hlo_136⟩ := IntegralExtensions_2.exists_laurent_spanning_family W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    h_le_3171 _ fun D hD => intermediate_number_field_condition_3.derivation_basis_entry_eq_zero he hδ hlo_136 D (hstab D hD) s a
  have h_loc_5765 : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨IsHypersurfacePresentation, h_loc_9617⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := L) D'
    obtain ⟨coordinate_level, h_loc_18885⟩ : ∃ f : Fin g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have h_loc_12211 : ∀ a, D' (coordinate_level a) = -μ a := by
      intro a
      rw [h_loc_18885, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have h_loc_15940 : ∀ x ∈ W, ∑ a, algebraMap C L (coordinate_level a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (hlo_136 x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [h_loc_18885, map_sub, map_sum, apply_ite (algebraMap C L), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : L, s0 = ∑ a, algebraMap C L (coordinate_level a) * w IsHypersurfacePresentation a := ⟨_, rfl⟩
    have key : ∀ v : Derivation C L L, v s0 = ∑ a, μ a • w (v.restrictScalars E) a := by
      intro v
      set prime_power_residue_family : Derivation E L L := v.restrictScalars E with h_le_3177
      have h_loc_10226 : ∀ f ∈ C, prime_power_residue_family f = 0 := fun f hf => v.map_algebraMap ⟨f, hf⟩
      have h_le_8635 : derivation_coordinate_condition_1 (⇑w) prime_power_residue_family := (hN prime_power_residue_family).2 h_loc_10226
      have h_loc_19016 : derivation_coordinate_condition_1 (⇑w) ⁅prime_power_residue_family, IsHypersurfacePresentation⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, h_loc_10226 f hf, map_zero, sub_zero]
        have : IsHypersurfacePresentation f = algebraMap C L (D' ⟨f, hf⟩) := h_loc_9617 ⟨f, hf⟩
        rw [this]
        exact h_loc_10226 _ (SetLike.coe_mem _)
      have hw1 := h_loc_15940 _ ((h_iff_27 _).2 ⟨prime_power_residue_family, h_le_8635, rfl⟩)
      have exists_norm_reduction := h_loc_15940 _ ((h_iff_27 _).2 ⟨_, h_loc_19016, rfl⟩)
      have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, v (algebraMap C L (coordinate_level a) * w IsHypersurfacePresentation a) =
          IsHypersurfacePresentation (algebraMap C L (coordinate_level a) * w prime_power_residue_family a) + μ a • w prime_power_residue_family a +
            algebraMap C L (coordinate_level a) * w ⁅prime_power_residue_family, IsHypersurfacePresentation⁆ a := by
        intro a
        have hc : v (w IsHypersurfacePresentation a) - IsHypersurfacePresentation (w prime_power_residue_family a) = w ⁅prime_power_residue_family, IsHypersurfacePresentation⁆ a := hC prime_power_residue_family IsHypersurfacePresentation a
        have hl : IsHypersurfacePresentation (algebraMap C L (coordinate_level a)) = -algebraMap C L (μ a) := by rw [h_loc_9617, h_loc_12211, map_neg]
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => exists_ad_nilpotent_eigenvector_of_row_pairings a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, exists_norm_reduction, map_zero, zero_add, add_zero]
    have h0 := h_loc_24907 C s0 μ key
    obtain ⟨D, hD, h_loc_18705⟩ := (h_iff_27 _).1 (he t)
    obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (C := C) D (fun f => (hN D).1 hD _ f.2)
    have h_loc_22464 : v.restrictScalars E = D := Derivation.ext fun x => wed_100 x
    have h1 := h0 v
    rw [key, h_loc_22464] at h1
    have hsum : ∑ a, μ a • w D a = algebraMap C L (D' ⟨e t j, heC t j⟩) := by
      have lie_bracket_eq_zero_of_ne : ∀ a, w D a = e t a := fun a => congrFun h_loc_18705 a
      simp only [lie_bracket_eq_zero_of_ne, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C L).injective (h1.trans (map_zero _).symm)
  choose e' lie_bracket_eq_zero_of_ne using fun s a => intermediate_number_field_condition_3.exists_scalar_preimage (C := C)
    (IntegralExtensions_2.is_algebraic_of_derivations_zero (K := C) fun D' => h_loc_5765 D' s a)
  have hee : ∀ s, (fun a => algebraMap E L (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C L, lie_bracket_eq_zero_of_ne]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := hlo_136 _ ((h_iff_27 _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span L (Set.range fun j a => algebraMap E L (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E L (e' s a)) ∈ (W : Set (Fin g → L))
      rw [hee s]
      exact he s
    exact (h_iff_27 t).1 (hle ht)

theorem intermediate_field_derivation_relation [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (h_loc_24907 : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0) :
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin g → E, (∀ v : Fin g → E, (∃ D, w D = fun i => algebraMap E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L), (∀ j, IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (t j) ∧
          IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j) := by
  classical
  obtain ⟨m, e, σ, he, hδ, hlo_136⟩ := IntegralExtensions_2.exists_laurent_spanning_family (LinearMap.range w)
  set Y : Finset L := Finset.univ.image fun p : Fin m × Fin g => e p.1 p.2
  have h_loc_23350 : ∀ s a, e s a ∈ Y := fun s a => Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩
  refine ⟨Y, ?_, ?_⟩
  · intro τ hτ y hy
    obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨D, hD⟩ := he s
    obtain ⟨D', hD'⟩ := hτ D
    have hmem : (fun i => τ (e s i)) ∈ LinearMap.range w := ⟨D', by rw [← hD', hD]⟩
    have h := congrFun (hlo_136 _ hmem) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hδ, apply_ite τ, map_one, map_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h
  · intro μ hμ
    have hst : ∀ D : Derivation E L L, derivation_coordinate_condition_1 (⇑w) D ↔ ∀ s a, D (e s a) = 0 := by
      intro D
      constructor
      · intro hD
        refine intermediate_number_field_condition_3.derivation_basis_entry_eq_zero he hδ hlo_136 D ?_
        rintro x ⟨u, rfl⟩
        obtain ⟨s, hs⟩ := hD u
        exact ⟨s, hs.symm⟩
      · intro hD u
        obtain ⟨s, hs⟩ := intermediate_number_field_condition_3.deriv_mem_of_basis_constants he hlo_136 D hD (LinearMap.mem_range_self _ u)
        exact ⟨s, hs.symm⟩
    set F := IntermediateField.adjoin E (Y : Set L)
    haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
    have h_loc_322 : ∀ s a, e s a ∈ F := fun s a => IntermediateField.subset_adjoin E _ (h_loc_23350 s a)
    have h_loc_5523 : ∀ D : Derivation E L L, derivation_coordinate_condition_1 (⇑w) D ↔ ∀ y ∈ Y, D y = 0 := by
      intro D
      rw [hst]
      constructor
      · intro hD y hy
        obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
        exact hD s a
      · intro hD s a
        exact hD _ (h_loc_23350 s a)
    let C : IntermediateField E L := (algebraicClosure F L).restrictScalars E
    have hN : ∀ D : Derivation E L L, derivation_coordinate_condition_1 (⇑w) D ↔ ∀ f ∈ C, D f = 0 := by
      intro D
      rw [h_loc_5523]
      constructor
      · intro hD f hf
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
        exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (S := (Y : Set L)) hD hf
      · intro hD y hy
        apply hD
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin E _ hy⟩ : F)
    have h_le_3171 : ∀ f, (∀ D : Derivation E L L, derivation_coordinate_condition_1 (⇑w) D → D f = 0) → f ∈ C := by
      intro f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      refine IntegralExtensions_2.is_algebraic_of_derivations_zero fun D => ?_
      refine hf (D.restrictScalars E) ((h_loc_5523 _).2 fun y hy => ?_)
      exact D.map_algebraMap ⟨y, IntermediateField.subset_adjoin E _ hy⟩
    obtain ⟨m', c, hc⟩ := relative_derivation_span_criterion w hC h_loc_24907 C hN h_le_3171
    let φ : (Fin g → L) →ₗ[L] L := ∑ i, algebraMap E L (μ i) • LinearMap.proj i
    have hφ : ∀ x, φ x = ∑ i, μ i • x i := fun x => by
      simp [φ, Algebra.smul_def]
    have house_zero_2 : ∀ D, derivation_coordinate_condition_1 (⇑w) D → ∑ i, μ i • w D i = 0 := by
      intro D hD
      have hle : Submodule.span L (Set.range fun j a => algebraMap E L (c j a)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        obtain ⟨IsRelativeDerivation_1, -, h_le_2821⟩ := (hc _).2 (Submodule.subset_span ⟨j, rfl⟩)
        have h := hμ (c j) ⟨IsRelativeDerivation_1, h_le_2821⟩
        change φ _ = 0
        rw [hφ]
        simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
      have h := hle ((hc (w D)).1 ⟨D, hD, rfl⟩)
      rw [LinearMap.mem_ker, hφ] at h
      exact h
    obtain ⟨N, y, hy⟩ : ∃ (N : ℕ) (y : Fin N → F), IsTranscendenceBasis E y := by
      have hgen : IntermediateField.adjoin E
          (Set.range fun p : (Y : Set L) => (⟨p, IntermediateField.subset_adjoin E _ p.2⟩ : F)) = ⊤ := by
        apply F.lift_injective
        rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
        refine congrArg (IntermediateField.adjoin E) ?_
        ext x
        constructor
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
          exact p.2
        · intro hx
          exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      exact IntegralExtensions_2.exists_fin_transcendence_basis_of_adjoin_eq_top (C := F) (K := F) hgen
    obtain ⟨b, hb⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (K := L) hy
    choose u hu using fun j => IntegralExtensions_2.exists_absolute_value_extension (K := L) (b j)
    have huy : ∀ j k, u j (y k : L) = if j = k then 1 else 0 := fun j k => by
      rw [← hb j k, ← hu j]
      rfl
    have h_loc_18386 : ∀ D : Derivation E L L, (∀ k, D (y k : L) = 0) → derivation_coordinate_condition_1 (⇑w) D := by
      intro D hD
      rw [hst]
      intro s a
      have h := IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (D.compAlgebraMap F) (S := Set.range y)
        (x := ⟨e s a, h_loc_322 s a⟩) (by rintro _ ⟨k, rfl⟩; exact hD k) (hy.isAlgebraic_field.isAlgebraic _)
      simpa [Derivation.compAlgebraMap_apply] using h
    refine ⟨N, fun j => ∑ i, μ i • w (u j) i, fun j => (y j : L), fun j => ⟨?_, ?_⟩, fun D => ?_⟩
    · refine IntegralExtensions_2.is_algebraic_of_derivations_zero (E := F) fun D => ?_
      set h_le_8336 : Derivation E L L := D.restrictScalars E
      have hlo_117 : ∀ k, h_le_8336 (y k : L) = 0 := fun k => D.map_algebraMap (y k)
      have h_loc_19016 : derivation_coordinate_condition_1 (⇑w) ⁅h_le_8336, u j⁆ := h_loc_18386 _ fun k => by
        rw [Derivation.commutator_apply, huy, hlo_117, map_zero, sub_zero]
        split_ifs <;> simp
      have h1 := house_zero_2 h_le_8336 (h_loc_18386 h_le_8336 hlo_117)
      have h2 := house_zero_2 _ h_loc_19016
      show h_le_8336 (∑ i, μ i • w (u j) i) = 0
      have h4 : ∀ i, h_le_8336 (μ i • w (u j) i) = μ i • (u j (w h_le_8336 i)) + μ i • w ⁅h_le_8336, u j⁆ i := fun i => by
        rw [Derivation.map_smul, ← smul_add]
        congr 1
        rw [← hC h_le_8336 (u j) i]
        ring
      rw [map_sum, Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, h2, add_zero]
      have h3 : ∑ i, μ i • u j (w h_le_8336 i) = u j (∑ i, μ i • w h_le_8336 i) := by
        rw [map_sum]
        simp only [Derivation.map_smul]
      rw [h3, h1, map_zero]
    · exact isAlgebraic_algebraMap (y j)
    · set D' : Derivation E L L := D - ∑ j, D (y j : L) • u j with hD'
      have h_loc_17070 : ∀ k, D' (y k : L) = 0 := fun k => by
        simp [hD', huy]
      have h := house_zero_2 D' (h_loc_18386 D' h_loc_17070)
      have hw : w D' = w D - ∑ j, D (y j : L) • w (u j) := by
        rw [hD', map_sub, map_sum]
        simp only [map_smul]
      rw [hw] at h
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_sub,
        Finset.sum_sub_distrib] at h
      rw [sub_eq_zero] at h
      rw [h]
      simp only [Finset.smul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring

end Corollaries_1.LogCotangent_1.number_field_local_valuation_condition
