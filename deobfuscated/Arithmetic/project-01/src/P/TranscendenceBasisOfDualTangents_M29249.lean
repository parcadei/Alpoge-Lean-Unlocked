module
public import P.ExistsExtensionToSupOfSubfields_M57594
public import P.LintegralProductFin_M98932

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace archimedean_height_product_formula
open MeasureTheory
open scoped ENNReal NNReal

theorem empty_tuple_sum : ∀ (J : Type) [Fintype J] (α : J → Type) (h : ∀ j, α j → ℝ≥0∞),
    ∑' t : (∀ j, α j), ∏ j, h j (t j) = ∏ j, ∑' a, h j a := by
  refine Fintype.induction_empty_option ?_ ?_ ?_
  · intro J J' _ e ih α h
    letI : Fintype J := Fintype.ofEquiv J' e.symm
    rw [← (Equiv.piCongrLeft α e).tsum_eq]
    have key : ∀ t : (∀ j, α (e j)), ∏ j', h j' (Equiv.piCongrLeft α e t j') = ∏ j, h (e j) (t j) := by
      intro t
      rw [← Fintype.prod_equiv e (fun j => h (e j) (t j)) (fun j' => h j' (Equiv.piCongrLeft α e t j'))]
      intro j
      rw [Equiv.piCongrLeft_apply_apply]
    simp_rw [key]
    rw [ih (fun j => α (e j)) (fun j => h (e j))]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  · intro α h
    simp only [Finset.univ_eq_empty, Finset.prod_empty, tsum_const, ENNReal.tsum_const]
    simp
  · intro J _ ih α h
    rw [← (Equiv.piOptionEquivProd (β := α)).symm.tsum_eq, ENNReal.tsum_prod']
    simp only [Fintype.prod_option, Equiv.piOptionEquivProd_symm_apply]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => α (some j)) (fun j => h (some j)), ENNReal.tsum_mul_right]

section
variable {J : Type} [Fintype J] {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra base_field (E j)] {F : Type} [Field F]
  [Algebra base_field F] (i : ∀ j, E j →ₐ[base_field] F) (R : ∀ j, Subalgebra base_field (E j))

abbrev integral_symplectic_subgroup : Subalgebra base_field F := Algebra.adjoin base_field (⋃ j, i j '' (R j : Set (E j)))

theorem inclusion_mem_integral_symplectic_subgroup (j : J) {r : E j} (hr : r ∈ R j) : i j r ∈ integral_symplectic_subgroup i R :=
  Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨j, r, hr, rfl⟩)

def inclusion (j : J) : R j →ₐ[base_field] integral_symplectic_subgroup i R :=
  ((i j).comp (R j).val).codRestrict _ fun r => inclusion_mem_integral_symplectic_subgroup i R j r.2

@[simp] theorem coe_inclusion_1 (j : J) (r : R j) : (inclusion i R j r : F) = i j r := rfl

theorem fg_generated_subalgebra (hR : ∀ j, (R j).FG) : (integral_symplectic_subgroup i R).FG := by
  classical
  choose s hs using hR
  refine ⟨Finset.univ.biUnion fun j => (s j).image (i j), le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Finset.coe_image,
      Set.mem_iUnion, Set.mem_image, Finset.mem_coe] at hy
    obtain ⟨j, a, ha, rfl⟩ := hy
    exact inclusion_mem_integral_symplectic_subgroup i R j (hs j ▸ Algebra.subset_adjoin ha)
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    obtain ⟨j, a, ha, rfl⟩ : ∃ j, ∃ a ∈ R j, i j a = y := by simpa using hy
    have h2 : i j a ∈ (Algebra.adjoin base_field (s j : Set (E j))).map (i j) := ⟨a, (hs j).symm ▸ ha, rfl⟩
    rw [AlgHom.map_adjoin] at h2
    refine Algebra.adjoin_mono ?_ h2
    intro b hb
    obtain ⟨c, hc, rfl⟩ := hb
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Finset.coe_image,
      Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    exact ⟨j, c, hc, rfl⟩

theorem is_fraction_ring_generated_subalgebra (hR : ∀ j, IsFractionRing (R j) (E j))
    (htop : IntermediateField.adjoin base_field (⋃ j, Set.range (i j)) = ⊤) : IsFractionRing (integral_symplectic_subgroup i R) F := by
  have key : ∀ z : F, ∃ r ∈ integral_symplectic_subgroup i R, ∃ s ∈ integral_symplectic_subgroup i R, z = r / s := by
    intro z
    refine IntermediateField.mem_adjoin_iff_div.1 ?_
    have hle : IntermediateField.adjoin base_field (⋃ j, Set.range (i j)) ≤
        IntermediateField.adjoin base_field (⋃ j, i j '' (R j : Set (E j))) := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      obtain ⟨j, e, rfl⟩ : ∃ j, ∃ e, i j e = y := by simpa using hy
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R j) e
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, a, a.2, rfl⟩))
        (IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, b, b.2, rfl⟩))
    exact hle (htop ▸ IntermediateField.mem_top)
  exact
    { map_units := fun ⟨y, hy⟩ => IsUnit.mk0 _ fun h => mem_nonZeroDivisors_iff_ne_zero.mp hy (Subtype.ext h)
      surj := fun z => by
        obtain ⟨r, hr, s, hs, rfl⟩ := key z
        by_cases h0 : s = 0
        · exact ⟨⟨0, 1⟩, by simp [h0]⟩
        · refine ⟨⟨⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h => h0 (congrArg Subtype.val h)⟩⟩, ?_⟩
          simp [div_mul_cancel₀ _ h0]
      exists_of_eq := fun {x y} h => ⟨1, by rw [Subtype.ext h]⟩ }

def joint_affine_model {g G : ℕ} (m : ∀ j, AffineFunctionFieldModel base_field (E j) g) (e : Fin G ≃ J × Fin g)
    (htop : IntermediateField.adjoin base_field (⋃ j, Set.range (i j)) = ⊤)
    (hT : IsTranscendenceBasis base_field fun n =>
      (inclusion i (fun j => (m j).ring) (e n).1 ((m (e n).1).coord (e n).2) : F)) : AffineFunctionFieldModel base_field F G where
  ring := integral_symplectic_subgroup i fun j => (m j).ring
  algebra_map_compatibility := fg_generated_subalgebra i _ fun j => (m j).algebra_map_compatibility
  isFractionRing := is_fraction_ring_generated_subalgebra i _ (fun j => (m j).isFractionRing) htop
  coord n := inclusion i _ (e n).1 ((m (e n).1).coord (e n).2)
  isTranscendenceBasis := hT
  coeff := ∏ j, inclusion i _ j (m j).coeff
  coeff_ne_zero := by
    intro h
    have h' : ((∏ j, inclusion i (fun j => (m j).ring) j (m j).coeff : integral_symplectic_subgroup i fun j => (m j).ring) : F) = 0 := by
      rw [h]; rfl
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_eq_zero_iff] at h'
    obtain ⟨j, -, hj⟩ := h'
    rw [coe_inclusion_1, map_eq_zero] at hj
    exact (m j).coeff_ne_zero (Subtype.ext hj)
end

theorem transcendence_basis_of_dual_tangents {F : Type} [Field F] [Algebra base_field F] {n : ℕ} {y : Fin n → F}
    (h : Dua_100 base_field y) : IsTranscendenceBasis base_field y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance


theorem finite_criterion_of_field_and_index (hH : finite_measure_hypothesis_2) (h_loc_6367 : finite_average_condition_1) : fundamental_bound_condition := by
  intro h_loc_2020 h_arg_1597 J _ E _ _ F _ _ i g G e φ x hind htop hx hφ σ hfin
  have hm : ∀ j, ∃ m : AffineFunctionFieldModel base_field (E j) g, (m.coeff : E j) = φ j ∧ ∀ k, (m.coord k : E j) = x j k :=
    fun j => ((h_loc_2020 base_field (E j) g).2 (φ j) (x j) (hx j) (hφ j)).1
  choose m parabolic_automorphism_and_mul_inv h_le_8669 using hm
  have hnorm : ∀ j, archimedean_height σ (φ j) (x j) = (m j).archimedean_contribution σ := by
    intro j
    have h := ((h_loc_2020 base_field (E j) g).1 (m j)).2 σ
    rw [parabolic_automorphism_and_mul_inv j] at h
    convert h using 2
    funext k
    exact (h_le_8669 j k).symm
  have hT : IsTranscendenceBasis base_field fun n =>
      (inclusion i (fun j => (m j).ring) (e n).1 ((m (e n).1).coord (e n).2) : F) := by
    refine transcendence_basis_of_dual_tangents ?_
    convert h_arg_1597 J E F i g G e φ x hind htop hx hφ using 2 with n
    simp [h_le_8669]
  set BoundedProductRing : ∀ j, Subalgebra base_field (E j) := fun j => (m j).ring
  set M := joint_affine_model i m e htop hT
  have h_loc_10337 := ((h_loc_2020 base_field F G).1 M).2 σ
  have hcoeff : (M.coeff : F) = ∏ j, i j (φ j) := by
    show ((∏ j, inclusion i BoundedProductRing j (m j).coeff : integral_symplectic_subgroup i BoundedProductRing) : F) = _
    rw [SubmonoidClass.coe_finset_prod]
    simp [parabolic_automorphism_and_mul_inv]
  have h_loc_18213 : (fun n => (M.coord n : F)) = fun n => i (e n).1 (x (e n).1 (e n).2) := by
    funext n
    show i (e n).1 ((m (e n).1).coord (e n).2 : E (e n).1) = _
    rw [h_le_8669]
  rw [hcoeff, h_loc_18213] at h_loc_10337
  rw [h_loc_10337]
  simp_rw [hnorm] at hfin ⊢
  letI : Algebra base_field ℂ := σ.toAlgebra
  choose ext ring_hom_ext_of_surjective_mod using fun t => hH J E F i BoundedProductRing ℂ hind t
  let Q := fun (j : J) (w : Fin g → ℂ) =>
    {ρ : (m j).ring →+* ℂ // ρ.comp (algebraMap base_field (m j).ring) = σ ∧ ∀ k, ρ ((m j).coord k) = w k}
  let algebraic_number_action_1 : ∀ j w, Q j w → (BoundedProductRing j →ₐ[base_field] ℂ) := fun j w ρ =>
    { ρ.1 with commutes' := fun c => congrArg (fun f : _ →+* ℂ => f c) ρ.2.1 }
  have hc : ∀ j k, M.coord (e.symm (j, k)) = inclusion i BoundedProductRing j ((m j).coord k) := by
    intro j k
    have key : ∀ p : J × Fin g, p = (j, k) →
        inclusion i BoundedProductRing p.1 ((m p.1).coord p.2) = inclusion i BoundedProductRing j ((m j).coord k) := by
      rintro _ rfl; rfl
    exact key _ (e.apply_symm_apply _)
  have h_mem_1423 : ∀ z : Fin G → ℂ,
      (∑' ρ : {ρ : M.ring →+* ℂ // ρ.comp (algebraMap base_field M.ring) = σ ∧ ∀ n, ρ (M.coord n) = z n},
        (‖ρ.1 M.coeff‖₊ : ℝ≥0∞) ^ 2) =
      ∏ j, ∑' ρ : Q j (fun k => z (e.symm (j, k))), (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    let compatible_residue_maps := {ρ : M.ring →+* ℂ // ρ.comp (algebraMap base_field M.ring) = σ ∧ ∀ n, ρ (M.coord n) = z n}
    let fwd : compatible_residue_maps → ∀ j, Q j (fun k => z (e.symm (j, k))) := fun ρ j =>
      ⟨ρ.1.comp (inclusion i BoundedProductRing j).toRingHom, RingHom.ext fun c => by
          have h := congrArg (fun f : _ →+* ℂ => f c) ρ.2.1
          show ρ.1 (inclusion i BoundedProductRing j (algebraMap base_field _ c)) = σ c
          rw [AlgHom.commutes]
          exact h,
        fun k => by show _ = z (e.symm (j, k)); rw [← ρ.2.2 (e.symm (j, k)), hc]; rfl⟩
    let bwd : (∀ j, Q j (fun k => z (e.symm (j, k)))) → compatible_residue_maps := fun t =>
      ⟨(ext fun j => algebraic_number_action_1 j _ (t j)).toRingHom, by exact (ext _).comp_algebraMap, fun n => by
        have h1 := ring_hom_ext_of_surjective_mod (fun j => algebraic_number_action_1 j _ (t j)) (e n).1 ((m (e n).1).coord (e n).2)
          (inclusion_mem_integral_symplectic_subgroup i BoundedProductRing (e n).1 ((m (e n).1).coord (e n).2).2)
        refine h1.trans ?_
        refine ((t (e n).1).2.2 (e n).2).trans ?_
        simp⟩
    let Φ : compatible_residue_maps ≃ ∀ j, Q j (fun k => z (e.symm (j, k))) :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun ρ => by
          apply Subtype.ext
          let h_loc_17941 : integral_symplectic_subgroup i BoundedProductRing →ₐ[base_field] ℂ :=
            { ρ.1 with commutes' := fun c => congrArg (fun f : _ →+* ℂ => f c) ρ.2.1 }
          have h : ext (fun j => algebraic_number_action_1 j _ (fwd ρ j)) = h_loc_17941 := by
            apply AlgHom.adjoin_ext
            intro y hy
            obtain ⟨j, r, hr, rfl⟩ : ∃ j, ∃ r ∈ BoundedProductRing j, i j r = y := by simpa using hy
            exact ring_hom_ext_of_surjective_mod _ j ⟨r, hr⟩ _
          exact congrArg AlgHom.toRingHom h
        right_inv := fun t => by
          funext j
          apply Subtype.ext
          exact RingHom.ext fun r => ring_hom_ext_of_surjective_mod _ j r _ }
    calc (∑' ρ : compatible_residue_maps, (‖ρ.1 M.coeff‖₊ : ℝ≥0∞) ^ 2)
        = ∑' ρ : compatible_residue_maps, ∏ j, (‖(Φ ρ j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 := by
          refine tsum_congr fun ρ => ?_
          have hmul : ρ.1 M.coeff = ∏ j, (Φ ρ j).1 (m j).coeff := map_prod ρ.1 _ _
          rw [hmul, nnnorm_prod, ENNReal.coe_finset_prod, ← Finset.prod_pow]
      _ = ∑' t : (∀ j, Q j (fun k => z (e.symm (j, k)))), ∏ j, (‖(t j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2 :=
          Φ.tsum_eq (fun t => ∏ j, (‖(t j).1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2)
      _ = _ := empty_tuple_sum J (fun j => Q j (fun k => z (e.symm (j, k))))
          (fun j ρ => (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2)
  have h_loc_3791 := h_loc_6367 J g G e (fun j w => ∑' ρ : Q j w, (‖ρ.1 (m j).coeff‖₊ : ℝ≥0∞) ^ 2) hfin
  unfold AffineFunctionFieldModel.archimedean_contribution
  exact (lintegral_congr h_mem_1423).trans h_loc_3791

end archimedean_height_product_formula

public theorem finite_criterion : fundamental_bound_condition :=
  archimedean_height_product_formula.finite_criterion_of_field_and_index archimedean_height_product_formula.finite_field_criterion archimedean_height_product_formula.finite_index_criterion_2


end w_arith.AbelianHeights_1.Dual
