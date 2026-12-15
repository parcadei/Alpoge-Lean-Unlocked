import P.PolynomialSizeBounds_M22050
import P.MapEvalNestedMvPolynomial_M09828

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
  NumberFieldPolynomials_7.FiltrationBreakpoints.PolynomialSubstitution_9
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

section PolynomialSubstitution_9
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ Unit)
  (c : γ → WittVector p (padic_matrix_set_transform p)) (n : ℕ) (hn : 0 < n)

private theorem auxiliary_polynomial_component (i : Fin (PolynomialSubstitution_9.polynomial_list (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜
    c)).length) :
    Fact (Irreducible (PolynomialSubstitution_9.indexed_polynomial_lift_1 (padic_matrix_set_transform p) s n (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜 c) hn i)) :=
  ⟨PolynomialSubstitution_9.indexed_lift_irreducible (padic_matrix_set_transform p) s n (PolynomialSubstitution_9.padic_auxiliary_polynomial_monic 𝓜 c) hn i⟩

private abbrev presentation_component_type (i : Fin (PolynomialSubstitution_9.polynomial_list (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜
    c)).length) : Type :=
  AdjoinRoot (PolynomialSubstitution_9.indexed_polynomial_lift_1 (padic_matrix_set_transform p) s n (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜 c) hn i)

private def presentation_component_map (i : Fin (PolynomialSubstitution_9.polynomial_list (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜 c)).length) :
    PolynomialSubstitution_9.polynomial_coefficient_ring (padic_matrix_set_transform p) s n →ₐ[padic_matrix_set_transform p] presentation_component_type 𝓜 c n hn i :=
  ((Algebra.ofId (PolynomialSubstitution_9.factorization_ring (padic_matrix_set_transform p) s n) (presentation_component_type 𝓜 c n hn i)).restrictScalars (padic_matrix_set_transform
      p)).comp
    (IsScalarTower.toAlgHom (padic_matrix_set_transform p) (PolynomialSubstitution_9.polynomial_coefficient_ring (padic_matrix_set_transform p) s n) (PolynomialSubstitution_9.factorization_ring (padic_matrix_set_transform p) s
        n))

private def indexed_witt_lift_1 (i : Fin (PolynomialSubstitution_9.polynomial_list (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜 c)).length)
    :
    WittCoordinateLift p (Fin s) (presentation_component_type 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then presentation_component_map 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem indexed_witt_lift_transform (i : Fin (PolynomialSubstitution_9.polynomial_list (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜
    c)).length) :
    ev (padic_matrix_set_transform p) (fun _ : Fin s => n) (indexed_witt_lift_1 𝓜 c n hn i) = presentation_component_map 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, indexed_witt_lift_1, w.2]
    rfl

private theorem auxiliary_embedding_injective (i : Fin (PolynomialSubstitution_9.polynomial_list (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜
    c)).length) :
    Function.Injective (presentation_component_map 𝓜 c n hn i) := by
  have := auxiliary_polynomial_component 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (PolynomialSubstitution_9.polynomial_coefficient_ring (padic_matrix_set_transform p) s n) (PolynomialSubstitution_9.factorization_ring (padic_matrix_set_transform p) s
      n)
  exact (algebraMap (PolynomialSubstitution_9.factorization_ring (padic_matrix_set_transform p) s n) (presentation_component_type 𝓜 c n hn i)).injective h

private theorem auxiliary_embedding_comp_constant (i : Fin (PolynomialSubstitution_9.polynomial_list (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜
    c)).length) :
    PolynomialSubstitution_9.matrix_period_point (indexed_witt_lift_1 𝓜 c n hn i) = (presentation_component_map 𝓜 c n hn i).comp
        (PolynomialSubstitution_9.constant_degree_atlas (padic_matrix_set_transform p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [PolynomialSubstitution_9.matrix_period_point, indexed_witt_lift_1, hn, PolynomialSubstitution_9.constant_degree_atlas,
        PolynomialSubstitution_9.coordinate_relation_term_3]

private theorem component_polynomial_evaluation (i : Fin (PolynomialSubstitution_9.polynomial_list (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜
    c)).length) :
    ((PolynomialSubstitution_9.indexed_polynomial_component (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜 c) i).map
      (PolynomialSubstitution_9.matrix_period_point (indexed_witt_lift_1 𝓜 c n hn i) :
        MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* presentation_component_type 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (PolynomialSubstitution_9.matrix_period_point (indexed_witt_lift_1 𝓜 c n hn i) :
      MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* presentation_component_type 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (PolynomialSubstitution_9.factorization_ring_hom (padic_matrix_set_transform p) s n hn) := by
    rw [auxiliary_embedding_comp_constant]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end PolynomialSubstitution_9

theorem arithmetic_bound_of_dedekind_valuations : polynomial_size_arithmetic_bound_1 := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : PolynomialSubstitution_9.padic_coordinate_polynomial 𝓜 c = 0
  · refine ⟨0, fun _ => padic_matrix_set_transform p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' scale_eq_1 v' h _ => ?_⟩
    exfalso
    have h0 : (eval_sum_vars (PolynomialSubstitution_9.witt_vector_family c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [PolynomialSubstitution_9.coeff_zero_nested_eval]
      change PolynomialSubstitution_9.matrix_period_point T' (PolynomialSubstitution_9.padic_coordinate_polynomial 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜 c with h_arg_8980
  have hq : q.Monic := PolynomialSubstitution_9.padic_auxiliary_polynomial_monic 𝓜 c
  have inst : ∀ i, Fact (Irreducible (PolynomialSubstitution_9.indexed_polynomial_lift_1 (padic_matrix_set_transform p) s n q hn i)) :=
      auxiliary_polynomial_component 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (presentation_component_type 𝓜 c n hn i))
      (v : WittCoordinateLift p Φ (presentation_component_type 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        WittCoordinatePoint 𝓜 p c (indexed_witt_lift_1 𝓜 c n hn i) Θ v := fun i =>
    PolynomialSubstitution_9.auxiliary_polynomial_specialization_bound 𝓜 hM hc _ _
      (by
        rw [auxiliary_embedding_comp_constant, AlgHom.comp_apply]
        intro h0
        have h1 : PolynomialSubstitution_9.constant_degree_atlas (padic_matrix_set_transform p) s n hn (PolynomialSubstitution_9.padic_coordinate_polynomial 𝓜 c) = 0 :=
          auxiliary_embedding_injective 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (PolynomialSubstitution_9.constant_degree_atlas_injective (padic_matrix_set_transform p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (PolynomialSubstitution_9.padic_auxiliary_polynomial_1 𝓜 c).map (PolynomialSubstitution_9.matrix_period_point (indexed_witt_lift_1 𝓜 c n hn
            i) :
            MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* presentation_component_type 𝓜 c n hn i) =
              (PolynomialSubstitution_9.indexed_polynomial_component q i * PolynomialSubstitution_9.polynomial_list_entry q i).map (PolynomialSubstitution_9.matrix_period_point
                  (indexed_witt_lift_1 𝓜 c n hn i) :
                MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* presentation_component_type 𝓜 c n hn i)
                    by rw [PolynomialSubstitution_9.indexed_factor_mul_complement hq i],
          Polynomial.map_mul, Polynomial.eval_mul, component_polynomial_evaluation, zero_mul])
  choose Θ v h_le_3767 exists_ad_nilpotent_eigenvector_of_row_pairings using hex
  let G : Option (Fin s) → MvPolynomial Φ (padic_matrix_set_transform p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have h_loc_23745 : ∀ i, vanishes_on_ideal I (PolynomialSubstitution_9.witt_vector_family c (presentation_component_type 𝓜 c n hn i)) :=
      fun i =>
    PolynomialSubstitution_9.solution_map (WittVector.map (algebraMap (padic_matrix_set_transform p) (presentation_component_type 𝓜 c n hn i))) hc
  have com_102 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm (PolynomialSubstitution_9.polynomial_list_entry q i))) =
        ((PolynomialSubstitution_9.polynomial_list_entry q i).map (PolynomialSubstitution_9.matrix_period_point (indexed_witt_lift_1 𝓜 c n hn j) :
          MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (h_loc_23745 j) (exists_ad_nilpotent_eigenvector_of_row_pairings j).1 (exists_ad_nilpotent_eigenvector_of_row_pairings j).2.1 (exists_ad_nilpotent_eigenvector_of_row_pairings j).2.2
    have h_mem_1968 := (hCe _ _ _ _ _ (h_loc_23745 j) (exists_ad_nilpotent_eigenvector_of_row_pairings j).1 (exists_ad_nilpotent_eigenvector_of_row_pairings j).2.1 (exists_ad_nilpotent_eigenvector_of_row_pairings j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (indexed_witt_lift_1 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff h_mem_1968
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, PolynomialSubstitution_9.aeval_option_equiv_symm]
    rfl
  refine ⟨(PolynomialSubstitution_9.polynomial_list q).length, presentation_component_type 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, indexed_witt_lift_1 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm (PolynomialSubstitution_9.polynomial_list_entry q i)),
    fun i => ⟨exists_ad_nilpotent_eigenvector_of_row_pairings i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [indexed_witt_lift_transform]; exact auxiliary_embedding_injective 𝓜 c n hn i
  · refine (PolynomialSubstitution_9.total_degree_aeval_le_of_weighted_homogeneous G hG _).trans ?_
    have hsym := PolynomialSubstitution_9.total_degree_option_equiv_symm_le_1 q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [h_arg_8980, PolynomialSubstitution_9.padic_auxiliary_polynomial_1, Polynomial.coeff_map]
        exact (PolynomialSubstitution_9.total_degree_nested_eval_le _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm (PolynomialSubstitution_9.indexed_polynomial_component q i) ≠ 0 := fun h =>
      (PolynomialSubstitution_9.indexed_component_monic hq i).ne_zero
        ((optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm (PolynomialSubstitution_9.polynomial_list_entry q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => PolynomialSubstitution_9.indexed_component_monic hq k).ne_zero
        ((optionEquivLeft (padic_matrix_set_transform p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← PolynomialSubstitution_9.indexed_factor_mul_complement hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [com_102]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (h_loc_23745 i) (exists_ad_nilpotent_eigenvector_of_row_pairings i).1 (exists_ad_nilpotent_eigenvector_of_row_pairings i).2.1 (exists_ad_nilpotent_eigenvector_of_row_pairings i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, PolynomialSubstitution_9.constant_coeff_specialized_polynomial, ←
          Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← PolynomialSubstitution_9.indexed_factor_mul_complement hq i, Polynomial.map_mul, Polynomial.derivative_mul,
          Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, h_le_3767 i, component_polynomial_evaluation] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [PolynomialSubstitution_9.polynomial_list_entry, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [h_le_3767 j]
      exact component_polynomial_evaluation 𝓜 c n hn j
  · intro Ω' _ _ T' scale_eq_1 v' h hinj
    have h_loc_2521 : vanishes_on_ideal I (PolynomialSubstitution_9.witt_vector_family c Ω') :=
      PolynomialSubstitution_9.solution_map (WittVector.map (algebraMap (padic_matrix_set_transform p) Ω')) hc
    obtain ⟨h_arg_8115, v'', h'', h_arg_6539, hv''⟩ := PolynomialSubstitution_9.exists_derivative_of_vanishing 𝓜 hM hc hn h
    let μ : PolynomialSubstitution_9.factorization_ring (padic_matrix_set_transform p) s n →ₐ[padic_matrix_set_transform p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (PolynomialSubstitution_9.polynomial_coefficient_ring (padic_matrix_set_transform p) s n) (PolynomialSubstitution_9.factorization_ring (padic_matrix_set_transform p) s
        n) x) =
        ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (padic_matrix_set_transform p)
        (fun _ : Fin s => n) T').comp (PolynomialSubstitution_9.constant_degree_atlas (padic_matrix_set_transform p) s n hn) =
            PolynomialSubstitution_9.matrix_period_point T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, PolynomialSubstitution_9.constant_degree_atlas, rename_X, PolynomialSubstitution_9.matrix_period_point, aeval_X, ev]
        exact aeval_X _ _
    have h_ne_zero_699 : (q.map (PolynomialSubstitution_9.matrix_period_point T' : MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* Ω')).eval
        (scale_eq_1.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (PolynomialSubstitution_9.constant_coeff_specialized_polynomial c T' scale_eq_1 𝓜.W).symm
    rw [← PolynomialSubstitution_9.prod_indexed_components hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h_ne_zero_699
    obtain ⟨i, -, hi⟩ := h_ne_zero_699
    have hcomp : (μ : PolynomialSubstitution_9.factorization_ring (padic_matrix_set_transform p) s n →+* Ω').comp (PolynomialSubstitution_9.factorization_ring_hom (padic_matrix_set_transform p)
        s n hn) =
        (PolynomialSubstitution_9.matrix_period_point T' : MvPolynomial (Fin s) (padic_matrix_set_transform p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have scaled_root_bound : Polynomial.eval₂ (μ : PolynomialSubstitution_9.factorization_ring (padic_matrix_set_transform p) s n →+* Ω') (scale_eq_1.coeff 0)
        (PolynomialSubstitution_9.indexed_polynomial_lift_1 (padic_matrix_set_transform p) s n q hn i) = 0 := by
      rw [PolynomialSubstitution_9.indexed_polynomial_lift_1, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (PolynomialSubstitution_9.indexed_polynomial_lift_1 (padic_matrix_set_transform p) s n q hn i) μ (scale_eq_1.coeff 0) scaled_root_bound
    have h_loc_19139 : ∀ x, χ (presentation_component_map 𝓜 c n hn i x) = ev (padic_matrix_set_transform p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of scaled_root_bound
    have h_loc_18004 : χ (AdjoinRoot.root _) = scale_eq_1.coeff 0 := AdjoinRoot.lift_root scaled_root_bound
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : presentation_component_type 𝓜 c n hn i →+* Ω') ∘
        PolynomialSubstitution_9.witt_vector_family c (presentation_component_type 𝓜 c n hn i) = PolynomialSubstitution_9.witt_vector_family c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : presentation_component_type 𝓜 c n hn i →+* Ω') ∘ indexed_witt_lift_1 𝓜 c n hn i =
        PolynomialSubstitution_9.witt_lift_transform n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, indexed_witt_lift_1, PolynomialSubstitution_9.witt_lift_transform]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, h_loc_19139, ev]
        exact aeval_X _ _
      · simp [hk]
    have h_loc_12400 := PolynomialSubstitution_9.presentation_map 𝓜 (WittVector.map (χ : presentation_component_type 𝓜 c n hn i →+* Ω'))
        (exists_ad_nilpotent_eigenvector_of_row_pairings i)
    rw [hP, hT] at h_loc_12400
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (padic_matrix_set_transform p) Ω').injective p
    have h_loc_16972 : WittVector.map (χ : presentation_component_type 𝓜 c n hn i →+* Ω') (Θ i) = h_arg_8115 := by
      refine PolynomialSubstitution_9.witt_simple_root_unique (𝓜.W.map (eval_sum_vars (PolynomialSubstitution_9.witt_vector_family c Ω')
          (PolynomialSubstitution_9.witt_lift_transform n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact h_loc_12400.2.1
      · rw [WittVector.map_coeff, h_le_3767 i, h_arg_6539]
        exact h_loc_18004.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ h_loc_2521 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have h_loc_1475 : WittVector.map (χ : presentation_component_type 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← h_loc_16972]
      exact h_loc_12400.2.2 f
    rw [← hv'' f j hj, ← h_loc_1475, WittVector.map_coeff]
    rfl

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
