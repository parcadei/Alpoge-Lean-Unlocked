module
public import P.AlgOfSizeOfMap_M84168
public import P.MemGenOfFixedByAut_M69488
public import P.AevalAlgHomApply_M81526

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module MvPolynomial w_arith.V.EffectiveForm_1

namespace valued_point_condition

theorem self_le_of_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (n := b + 2) (by omega) (b + 2)).trans (hG.2 b))

theorem iterate_le_majorant {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {i b : ℕ} (hi : i ≤ G^[99] b) : G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => self_le_of_prime_power_window_1 blo_104.1 x) hi b).trans (blo_104.2 b)

theorem iterate_growth_absorb_linear {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 3 * G^[20] b + 20 ≤ G^[99] b := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x => self_le_of_prime_power_window_1 hG x
  have h4 : 4 ≤ G^[20] b := by
    have h1 : G^[1] b ≤ G^[20] b := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (by norm_num) b
    have h2 : 4 ≤ G b := by
      refine le_trans ?_ (hG.2 b)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h2.trans h1
  have h21 : G (G^[20] b) ≤ G^[99] b := by
    rw [← Function.iterate_succ_apply' G 20 b]
    exact Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (by norm_num) b
  have hp : 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := by
    calc 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ 2 := by nlinarith
      _ ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact hp.trans ((hG.2 _).trans h21)

theorem marked_coordinate_relation {S : SmoothHomogeneousPresentation} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.homogeneous_chart_data g θ) :
    S.homogeneous_chart_data g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_loc_15469, h_arg_11062⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_loc_15469.mono h, h_arg_11062⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem point_coordinate_condition_mono {S : SmoothHomogeneousPresentation} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.FieldValuedPoint L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.field_point_coordinate_condition_1 g δ o b T) : S.field_point_coordinate_condition_1 g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩


theorem homogeneous_chart_extension_bound {G G' : ℕ → ℕ} (hAC : theta_embedding_of_point_specialization) (hIS : exists_valuation_subgroup) (blo_104 : theta_locus_at 1 G G')
    (hT : GrowthDualityHypotheses G) (hRS : alg_size_bound_of_polynomial_root G) (h_loc_4848 : local_valuation_property G) (h_mem_603 : normalized_homogeneous_specialization G)
    (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k) (hS : S.homogeneous_chart_data g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (int_109 : S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀) (h_loc_8499 : S.binary_witt_polynomials Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.FieldValuedPoint Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.FieldPointCoordinateData g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded_1 (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.FieldValuedPoint S.E) (distinguished_filtration : Fin (S.r + 1) → S.E), s.BaseChangeCompatibility distinguished_filtration →
        (∀ l, Exceptional_1 (G^[4] g) fun _ : Unit => distinguished_filtration l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction_1 τ s)).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧ aeval x q ≠ 0) →
        ∃ (n : ℕ) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C), 0 < n ∧ n ≤ G' g ∧ S.ω.projective_chart_condition_1 o' y ∧
          (∀ l, Alg_102 (G' g) Γ.u (y l) ∧
            algebraMap C Ω (y l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
          (∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
            (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
            ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value_1 b o' y D') =
              n • ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.arithmeticAction_1 τ s)).BaseChangeCompatibility x ∧ x h_loc_18639 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            IntegralAt_1 S.ω.Λ O fun l => algebraMap C Ω (y l) := by
  classical
  have hG := blo_104.1
  have h_loc_22492 : Pol_100.is_adapted_family G := hT.1.2.1
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap S.k C).injective
  obtain ⟨q, hqb, h_arg_355, hA⟩ :=
    homogeneous_chart_duality_bound hAC hG hT hRS h_loc_4848 h_mem_603 S g θ hS K₀ Z h_loc_18639 ζ T₀ int_109 h_loc_8499 Ω C P o ξ Γ
  refine ⟨q, hqb, h_arg_355, fun s distinguished_filtration hs uniform_points_of_torsion_orbit_sum hlo_168 => ?_⟩
  obtain ⟨A, h_ne_zero_421, h_loc_11736, h_loc_2928, h_loc_1535, h_arg_10327, h_loc_7295⟩ := hA s distinguished_filtration hs uniform_points_of_torsion_orbit_sum hlo_168
  choose! a' extend_integer_vector distinguished_group_element is_unit_of_matrix_base_change hya h_analytic_40 hsa using h_loc_1535
  have hu : AlgebraicIndependent ℚ Γ.u := by
    have h1 : AlgebraicIndependent ℚ (fun i => algebraMap C Ω (Γ.u i)) := by
      simpa using Γ.basis.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom h1
  have hn : 0 < A.card := Finset.card_pos.2 h_ne_zero_421
  let e := A.equivFin
  have h_le_3357 : g ≤ G^[20] g :=
    Function.monotone_iterate_of_id_le (fun x => self_le_of_prime_power_window_1 hG x) (Nat.zero_le 20) g
  obtain ⟨o', z, hz, h_lt_119, hzs⟩ := SmoothHomogeneousPresentation.independent_coordinates_bound S h_loc_22492 hG (marked_coordinate_relation h_le_3357 hS) hu hn
    (fun i => a' (e.symm i).1) (fun i => distinguished_group_element (e.symm i).1) (fun i => h_analytic_40 _ (e.symm i).2)
    (fun i l => hsa _ (e.symm i).2 l)
  have h_loc_4003 : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) (∑ i, a' (e.symm i).1) = ∑ a ∈ A, a := by
    rw [map_sum, ← Finset.sum_coe_sort A (fun a => a), ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (is_unit_of_matrix_base_change _ (e.symm i).2).symm
  have h_mem_2341 : (∑ a ∈ A, a).BaseChangeCompatibility fun l => algebraMap C Ω (z l) := by
    rw [← h_loc_4003]
    exact S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) h_lt_119
  have h_mem_1646 : S.ω.projective_chart_condition_1 o' fun l => algebraMap C Ω (z l) :=
    subfield_derivation_condition.projective_chart_map (IsScalarTower.toAlgHom S.k C Ω) hz
  have h_loc_21002 := iterate_growth_absorb_linear hG g
  refine ⟨A.card, o', z, hn, h_loc_11736.trans (iterate_le_majorant blo_104 (by omega)), hz, fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (hzs l).mono ?_
    rw [← Function.iterate_add_apply]
    exact iterate_le_majorant blo_104 (by omega)
  · set w : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
    have hgen : gen w = IntermediateField.adjoin ℚ (Set.range w) := rfl
    have hw : ∀ i, w i ∈ gen w := fun i => by rw [hgen]; exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have exists_mvpolynomial_of_bivariate : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval w p ∈ gen w := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simpa using intCast_mem (gen w) c
      | add p p' hp hp' => simpa using add_mem hp hp'
      | mul_X p i hp => simpa using mul_mem hp (hw i)
    have hk : ∀ c : S.k, algebraMap S.k Ω c ∈ gen w := fun c => by
      obtain ⟨_, hD, -⟩ := hS
      let φ : S.k →ₐ[ℚ] Ω := (algebraMap S.k Ω).toRatAlgHom
      have hc : φ c ∈ (IntermediateField.adjoin ℚ {θ}).map φ :=
        (IntermediateField.mem_map _).2 ⟨c, by rw [hD.1]; trivial, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
      exact (IntermediateField.adjoin_simple_le_iff.2 (hw none)) hc
    have hle : gen (fun i => algebraMap C Ω (Γ.u i)) ≤ gen w := by
      show IntermediateField.adjoin ℚ _ ≤ _
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, p', -, -, hp', hpp⟩ := Γ.quot i
      have hx : algebraMap C Ω (Γ.u i) = aeval w p / aeval w p' := by
        rw [eq_div_iff hp', mul_comm]; exact hpp
      show algebraMap C Ω (Γ.u i) ∈ (gen w : Set Ω)
      rw [SetLike.mem_coe, hx]; exact div_mem (exists_mvpolynomial_of_bivariate p) (exists_mvpolynomial_of_bivariate p')
    apply mem_gen_of_fixed_by_aut (k := S.k) w hk
    · obtain ⟨pp, hp0, hpx⟩ := (Γ.closure (algebraMap C Ω (z l))).1 ⟨z l, rfl⟩
      refine ⟨pp.map (IntermediateField.inclusion hle).toRingHom,
        (Polynomial.map_ne_zero_iff (IntermediateField.inclusion hle).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
    · intro σ hσ
      have h_loc_19754 : ∀ l, σ (ξ l) = ξ l := fun l => hσ (some l)
      have h_le_562 : A.image (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) = A :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a ha => h_loc_2928 σ h_loc_19754 a ha)
          (by rw [Finset.card_image_of_injective _ (S.G.map_injective_1 S.homogeneous _)])
      have hs := Finset.sum_image (f := fun x : S.G.FieldValuedPoint Ω => x) (s := A)
        (g := S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) fun x _ y _ h => S.G.map_injective_1 S.homogeneous _ h
      rw [h_le_562] at hs
      have h_loc_19565 : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (∑ a ∈ A, a) = ∑ a ∈ A, a := by
        rw [map_sum]; exact hs.symm
      have h_loc_249 : (∑ a ∈ A, a).BaseChangeCompatibility fun l => σ (algebraMap C Ω (z l)) := by
        rw [← h_loc_19565]; exact S.G.base_change_compatibility_map S.homogeneous (σ : Ω →ₐ[S.k] Ω) h_mem_2341
      obtain ⟨c, -, hc⟩ := h_mem_2341.exists_nonzero_smul_of_common_image h_loc_249
      have hc1 : c = 1 := by
        have := congrFun hc o'
        simp only [hz.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
        exact this.symm
      have := congrFun hc l
      rw [hc1, one_smul] at this
      exact this
  · intro D D' h_loc_17824 i
    rw [lie_subalgebra_valuation_condition.scalar_tower_linear_forms S.ω Γ.lam o' z D' D h_loc_17824 i]
    have wed_100 : ∀ b, S.ω.value_1 b o' (fun l => algebraMap C Ω (z l)) D = S.point_derivation_coordinate D (∑ a ∈ A, a) b := fun b => by
      rw [SmoothHomogeneousPresentation.point_derivation_coordinate, S.G.sum_assignment_terms S.homogeneous b (D.restrictScalars S.k) h_mem_2341 h_mem_1646]
      rfl
    have hsum : ∀ b, S.point_derivation_coordinate D (∑ a ∈ A, a) b = ∑ a ∈ A, S.point_derivation_coordinate D a b := fun b => map_sum _ _ _
    simp only [wed_100, hsum, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.smul_sum, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a ha => h_arg_10327 a ha D i
  · intro O hE trace_bound_of_entry_bounds
    obtain ⟨T, hT'⟩ := hIS S.k S.r S.ι S.ρ S.homogeneous S.ω S.G
    obtain ⟨H, hH⟩ := hT' Ω O fun t _ => by rw [IsScalarTower.algebraMap_apply S.k S.E Ω]; exact hE _
    refine (hH _ _ h_mem_2341).1 (H.sum_mem fun a ha => ?_)
    obtain ⟨x, hx, hxI⟩ := h_loc_7295 O hE trace_bound_of_entry_bounds a ha
    exact (hH a x hx).2 hxI

end valued_point_condition

end Corollaries_1.LogCotangent_1
