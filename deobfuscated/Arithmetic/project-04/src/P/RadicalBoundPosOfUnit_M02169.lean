import P.DirectionalValuationData_M17190

noncomputable section

open Set Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

section h_arg_2569
variable {X E E' S I I' : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace S] [TopologicalSpace I] [TopologicalSpace I']

private theorem evenly_covered_pullback {q : E → S} {y : X → S} (hy : Continuous y) {x : X}
    (h : IsEvenlyCovered q (y x) I) :
    IsEvenlyCovered (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) x I := by
  obtain ⟨hI, U, hxU, hU, h_mem_2319, H, hH⟩ := h
  have hmem : ∀ z : (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) ⁻¹' (y ⁻¹' U), z.1.1.2 ∈ q ⁻¹' U :=
    fun z => by
      have h1 : y z.1.1.1 ∈ U := z.2
      rw [mem_preimage, ← z.1.2]
      exact h1
  have hlo_120 : ∀ w : (y ⁻¹' U) × I, y w.1.1 = q (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  refine ⟨hI, y ⁻¹' U, hxU, hU.preimage hy,
    hU.preimage (hy.comp (continuous_fst.comp continuous_subtype_val)), ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun z := (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2)
        invFun w := ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), hlo_120 w⟩, w.1.2⟩
        left_inv z := by
          have he : ((⟨y z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2) : U × I) = H ⟨z.1.1.2, hmem z⟩ :=
            Prod.ext (Subtype.ext ((hH _).trans z.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, Homeomorph.symm_apply_apply]
        right_inv w := by
          have he : (⟨(H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1, hmem ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), hlo_120 w⟩,
              w.1.2⟩⟩ : q ⁻¹' U) = H.symm (⟨y w.1.1, w.1.2⟩, w.2) := rfl
          simp only [he, Homeomorph.apply_symm_apply]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · intro; rfl

private theorem evenly_covered_fiber_product {q : E → S} {q' : E' → S} {s : S}
    (h : IsEvenlyCovered q s I) (h' : IsEvenlyCovered q' s I') :
    IsEvenlyCovered (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) s (I × I') := by
  obtain ⟨hI, U, hsU, hU, h_mem_2319, H, hH⟩ := h
  obtain ⟨hI', U', h_loc_21893, hU', h_loc_19212, H', h_le_7456⟩ := h'
  have hopen : IsOpen ((fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U')) := by
    have : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =
        (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.1) ⁻¹' (q ⁻¹' U) ∩
          (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.2) ⁻¹' (q' ⁻¹' U') := by
      ext p
      simp only [mem_preimage, mem_inter_iff, p.2]
    rw [this]
    exact (h_mem_2319.preimage (by fun_prop)).inter (h_loc_19212.preimage (by fun_prop))
  have h_loc_11548 : ∀ p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U'), p.1.1.2 ∈ q' ⁻¹' U' :=
    fun p => by
      have h1 : q p.1.1.1 ∈ U ∩ U' := p.2
      rw [mem_preimage, ← p.1.2]
      exact h1.2
  have hq : ∀ w : (U ∩ U' : Set S) × (I × I'), q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 = w.1.1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  have hq' : ∀ w : (U ∩ U' : Set S) × (I × I'), q' (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1 = w.1.1 := fun w => by
    rw [← h_le_7456, H'.apply_symm_apply]
  have hc : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.1, p.2.1⟩ : q ⁻¹' U) := by fun_prop
  have hc' : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.2, h_loc_11548 p⟩ : q' ⁻¹' U') := by fun_prop
  have h_loc_4405 : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') => q p.1.1.1 := by
    exact (continuous_subtype_val.comp (H.continuous.comp hc).fst).congr fun p => hH _
  refine ⟨inferInstance, U ∩ U', ⟨hsU, h_loc_21893⟩, hU.inter hU', hopen, ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun p := (⟨q p.1.1.1, p.2⟩, ((H ⟨p.1.1.1, p.2.1⟩).2, (H' ⟨p.1.1.2, h_loc_11548 p⟩).2))
        invFun w := ⟨⟨((H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1, (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1),
          (hq w).trans (hq' w).symm⟩, by
            show q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 ∈ U ∩ U'
            rw [hq w]; exact w.1.2⟩
        left_inv p := by
          have he : ((⟨q p.1.1.1, p.2.1⟩, (H ⟨p.1.1.1, p.2.1⟩).2) : U × I) = H ⟨p.1.1.1, p.2.1⟩ :=
            Prod.ext (Subtype.ext (hH ⟨p.1.1.1, p.2.1⟩).symm) rfl
          have lie_bracket_eq_zero_of_ne : ((⟨q p.1.1.1, p.2.2⟩, (H' ⟨p.1.1.2, h_loc_11548 p⟩).2) : U' × I') = H' ⟨p.1.1.2, h_loc_11548 p⟩ :=
            Prod.ext (Subtype.ext ((h_le_7456 _).trans p.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, lie_bracket_eq_zero_of_ne, Homeomorph.symm_apply_apply]
        right_inv w := by
          refine Prod.ext (Subtype.ext (hq w)) ?_
          have h1 := congrArg Prod.snd (H.apply_symm_apply (⟨w.1.1, w.1.2.1⟩, w.2.1))
          have h2 := congrArg Prod.snd (H'.apply_symm_apply (⟨w.1.1, w.1.2.2⟩, w.2.2))
          exact Prod.ext h1 h2
        continuous_toFun :=
          (h_loc_4405.subtype_mk _).prodMk ((H.continuous.comp hc).snd.prodMk (H'.continuous.comp hc').snd)
        continuous_invFun := by fun_prop }
  · intro; rfl

end h_arg_2569

section h_arg_6266
variable {X : Type} [TopologicalSpace X] {n d : ℕ}

private def graded_space_product (E E' : GradedTopologicalSpace d) : GradedTopologicalSpace d where
  E := {p : E.E × E'.E // E.q p.1 = E'.q p.2}
  q p := E.q p.1.1
  deg := E.deg * E'.deg
  deg_pos := Nat.mul_pos E.deg_pos E'.deg_pos
  covering y hy := (evenly_covered_fiber_product (E.covering y hy) (E'.covering y hy)).to_isEvenlyCovered_preimage
  card y hy := by
    have himage : Subtype.val '' ((fun p : {p : E.E × E'.E // E.q p.1 = E'.q p.2} => E.q p.1.1) ⁻¹' {y}) =
        (E.q ⁻¹' {y}) ×ˢ (E'.q ⁻¹' {y}) := by
      ext p
      constructor
      · rintro ⟨p, hp, rfl⟩
        simp only [mem_preimage, mem_singleton_iff] at hp
        exact ⟨hp, show E'.q p.1.2 = y from p.2.symm.trans hp⟩
      · rintro ⟨hp, hp'⟩
        simp only [mem_preimage, mem_singleton_iff] at hp hp'
        exact ⟨⟨p, hp.trans hp'.symm⟩, hp, rfl⟩
    rw [← Subtype.val_injective.encard_image, himage, encard_prod, E.card y hy, E'.card y hy]
    push_cast
    rfl

private theorem compatible_chart_pullback_proj (U : BoundaryClosedFlags X n) {y : X → Space_1 (d + 2)} (hy : U.boundary_flag_compatible y) (E : GradedTopologicalSpace (d + 2)) :
    U.Isc_100 (E.proj y) E.deg := by
  refine ⟨fun x _ => (evenly_covered_pullback hy.1 (E.covering (y x) (hy.2.1 x).1)).to_isEvenlyCovered_preimage,
    fun x _ => ?_⟩
  have hinj : InjOn (fun z : E.Over y => z.1.2) (E.proj y ⁻¹' {x}) := by
    intro z hz w hw h
    simp only [mem_preimage, mem_singleton_iff, GradedTopologicalSpace.proj] at hz hw
    exact Subtype.ext (Prod.ext (hz.trans hw.symm) h)
  have himage : (fun z : E.Over y => z.1.2) '' (E.proj y ⁻¹' {x}) = E.q ⁻¹' {y x} := by
    ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, GradedTopologicalSpace.proj] at hz ⊢
      rw [← z.2, hz]
    · intro he
      exact ⟨⟨(x, e), (mem_singleton_iff.1 he).symm⟩, rfl, rfl⟩
  rw [← hinj.encard_image, himage, E.card _ (hy.2.1 x).1]

private theorem separated_basis_sum (orbit_height : meromorphic_differential_condition) (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition) {ι : Type*} (s : Finset ι)
    (B : ι → X → ℝ) (h : ∀ i ∈ s, U.SeparatedBasisData (B i)) : U.SeparatedBasisData (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, house_zero_2, -, log_height_add_le_of_finrank_le, -⟩ := orbit_height n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using house_zero_2
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact log_height_add_le_of_finrank_le _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem differentiable_function_sub (orbit_height : meromorphic_differential_condition) (U : BoundaryClosedFlags X n) (hU : U.radial_contraction_condition) {f g : X → ℂ}
    (hf : U.is_differentiable_function f) (hg : U.is_differentiable_function g) : U.is_differentiable_function fun x => f x - g x := by
  obtain ⟨exists_mvpolynomial_of_bivariate, h_loc_16034, heq, -⟩ := orbit_height n X U hU
  have hc : U.is_differentiable_function fun _ => (-1 : ℂ) := heq _ _ (exists_mvpolynomial_of_bivariate (MvPolynomial.C (-1))) fun x _ => by simp
  exact heq _ _ (h_loc_16034 _ _ hf (h_loc_16034 _ _ hc hg).2).1 fun x _ => by simp [sub_eq_add_neg]

private theorem radical_bound_pos_of_unit {U : BoundaryClosedFlags X n} {y : X → Space_1 (d + 2)} (hy : U.boundary_flag_compatible y) (x : X) : 0 < exists_bounded_radical_certificate (y x) := by
  have h1 : ‖y x 1‖ ^ 2 ≤ exists_bounded_radical_certificate (y x) :=
    Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
  rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
  linarith

private theorem separated_basis_of_boundary_compatible {U : BoundaryClosedFlags X n} {y : X → Space_1 (d + 2)} (hy : U.boundary_flag_compatible y) : U.SeparatedBasisData (exists_bounded_degree_map y) :=
  ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨radical_bound_pos_of_unit hy x, rfl⟩⟩

private theorem separated_basis_log_distance (orbit_height : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {y : X → Space_1 (d + 2)}
    (hy : U.boundary_flag_compatible y) {i j : Fin (d + 2)} (hij : i ≠ j) :
    U.SeparatedBasisData fun x => Real.log (‖y x i - y x j‖ ^ 2) := by
  refine ⟨1, fun _ x => y x i - y x j, fun _ => differentiable_function_sub orbit_height U hU (hy.2.2 i) (hy.2.2 j), fun x _ => ?_⟩
  have hsq : PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (fun (_ : Fin 1) x => y x i - y x j) x = ‖y x i - y x j‖ ^ 2 := by
    simp [PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2, rfl⟩

private theorem log_distance_gap_nonneg {U : BoundaryClosedFlags X n} {y : X → Space_1 (d + 2)} (hy : U.boundary_flag_compatible y) (x : X)
    {i j : Fin (d + 2)} (hij : i ≠ j) : 0 ≤ exists_bounded_degree_map y x - Real.log (‖y x i - y x j‖ ^ 2) + Real.log 2 := by
  have hN := radical_bound_pos_of_unit hy x
  have ha : 0 < ‖y x i - y x j‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2
  have h_loc_7251 : ‖y x i‖ ^ 2 + ‖y x j‖ ^ 2 ≤ exists_bounded_radical_certificate (y x) := by
    rw [← Finset.sum_pair (f := fun k => ‖y x k‖ ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => by positivity
  have h_loc_16003 : ‖y x i - y x j‖ ≤ ‖y x i‖ + ‖y x j‖ := norm_sub_le _ _
  have hle : ‖y x i - y x j‖ ^ 2 ≤ 2 * exists_bounded_radical_certificate (y x) := by
    nlinarith [norm_nonneg (y x i - y x j), sq_nonneg (‖y x i‖ - ‖y x j‖)]
  have exh_100 := Real.log_le_log ha hle
  rw [Real.log_mul two_ne_zero hN.ne'] at exh_100
  simp only [exists_bounded_degree_map]
  linarith

private theorem specialization_is_regular_real_function (orbit_height : meromorphic_differential_condition) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {y : X → Space_1 (d + 2)}
    (hy : U.boundary_flag_compatible y) : U.regular_real_function (exists_aeval_compatible_specialization y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, exists_bounded_degree_map y, ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i,
    fun x => Real.log (‖y x i - y x j‖ ^ 2),
    separated_basis_sum orbit_height U hU _ _ fun i _ => separated_basis_sum orbit_height U hU _ _ fun j _ => separated_basis_of_boundary_compatible hy,
    separated_basis_sum orbit_height U hU _ _ fun i _ => separated_basis_sum orbit_height U hU _ _ fun j hj =>
      separated_basis_log_distance orbit_height hU hy (Finset.ne_of_mem_erase hj).symm, ?_⟩
  funext x
  simp only [exists_aeval_compatible_specialization, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]

private theorem theta_nonneg_of_dominates {U : BoundaryClosedFlags X n} {y : X → Space_1 (d + 2)} (hy : U.boundary_flag_compatible y) : U.Le 0 (exists_aeval_compatible_specialization y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, Real.log 2, fun x _ => ?_⟩
  simp only [Pi.zero_apply, exists_aeval_compatible_specialization, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
    log_distance_gap_nonneg hy x (Finset.ne_of_mem_erase hj).symm

end h_arg_6266

theorem differentiable_continuity_condition_1 : directional_differentiability_condition_1 := by
  intro l n d X _ U y hU hy
  have orbit_height := l.germ_control_of_bounded_norm
  refine ⟨separated_basis_of_boundary_compatible hy, specialization_is_regular_real_function orbit_height hU hy, theta_nonneg_of_dominates hy,
    fun V J h_mem_788 => ⟨hy.1, hy.2.1, fun i => h_mem_788.2.2.2.1 _ (hy.2.2 i)⟩,
    fun E => ⟨continuous_fst.comp continuous_subtype_val, compatible_chart_pullback_proj U hy E⟩, ?_⟩
  intro X' _ π e hπ h_loc_17325
  refine ⟨⟨hy.1.comp h_loc_17325, fun x => hy.2.1 (π x), fun i => (l.cover n X X' U π e hU hπ).2.2.2.1 _ (hy.2.2 i)⟩, ?_⟩
  rintro E ⟨E₀, ι, h_loc_21181, h_arg_4511, hinj⟩
  refine ⟨graded_space_product E₀ E, fun z => ⟨(ι z.1.1, z.1.2), (h_arg_4511 z.1.1).trans z.2⟩, ?_, fun z => h_arg_4511 z.1.1, ?_⟩
  · exact (((h_loc_21181.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  · intro z w h
    have h_loc_16344 : π z.1.1 = π w.1.1 := congrArg Prod.fst h
    have hzw := congrArg Prod.snd h
    have hι : ι z.1.1 = ι w.1.1 := congrArg (fun p : (graded_space_product E₀ E).E => p.1.1) hzw
    have hE : z.1.2 = w.1.2 := congrArg (fun p : (graded_space_product E₀ E).E => p.1.2) hzw
    exact Subtype.ext (Prod.ext (hinj (Prod.ext h_loc_16344 hι)) hE)

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
