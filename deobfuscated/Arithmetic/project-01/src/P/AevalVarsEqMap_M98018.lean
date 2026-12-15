module
public import P.ExistsApproximateRoot_M68265

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.local_relation_bound

open MvPolynomial Module Fintype

theorem exists_monic_relation_over_generators {κ σ K : Type} [Field K] [CharZero K] (z : κ → K) (t : σ → κ)
    (hind : AlgebraicIndependent ℚ (z ∘ t)) (k : κ) (hk : IsIntegral (number_field_absolute_value_condition_33.rat_adjoin_range (z ∘ t)) (z k)) :
    ∃ G : Polynomial (MvPolynomial σ ℚ), G.Monic ∧
      aeval z ((G.map (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom).eval (X k)) = 0 := by
  obtain ⟨p, projection_intertwines_matrix, hp⟩ := hk
  have hmem : ∀ g, aeval (z ∘ t) g ∈ number_field_absolute_value_condition_33.rat_adjoin_range (z ∘ t) := fun g => by
    rw [number_field_absolute_value_condition_33.rat_adjoin_range, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨g, rfl⟩
  let family_projection_1 : MvPolynomial σ ℚ →ₐ[ℚ] number_field_absolute_value_condition_33.rat_adjoin_range (z ∘ t) := (aeval (z ∘ t)).codRestrict _ hmem
  have hsurj : Function.Surjective family_projection_1 := by
    rintro ⟨c, hc⟩
    rw [number_field_absolute_value_condition_33.rat_adjoin_range, Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨g, rfl⟩ := hc
    exact ⟨g, rfl⟩
  have hinj : Function.Injective family_projection_1 := fun a b h =>
    (algebraicIndependent_iff_injective_aeval.mp hind) (congrArg Subtype.val h)
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective family_projection_1.toRingHom hsurj p
  refine ⟨G, Polynomial.monic_of_injective hinj projection_intertwines_matrix, ?_⟩
  have key : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom.comp
      (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom =
      (algebraMap (number_field_absolute_value_condition_33.rat_adjoin_range (z ∘ t)) K).comp family_projection_1.toRingHom := by
    refine RingHom.ext fun g => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
    rfl
  have h1 := map_eval_map (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom
    (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom G (X k)
  have h2 : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom (X k) = z k := by simp
  have h3 : ((G.map family_projection_1.toRingHom).map (algebraMap (number_field_absolute_value_condition_33.rat_adjoin_range (z ∘ t)) K)).eval (z k) = 0 := by
    rw [Polynomial.eval_map]; exact hp
  rw [key, ← Polynomial.map_map, h2, h3] at h1
  exact h1

theorem aeval_vars_eq_map {κ : Type} (p : MvPolynomial κ ℤ) :
    aeval (R := ℤ) (X : κ → MvPolynomial κ ℚ) p = map (Int.castRingHom ℚ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp]

theorem local_relation_bound_of_integrality (hA : locally_principal_mod_aeval_ker) (hB : exists_nonsingular_minor_of_kernel_bound) (hC : exists_not_dvd_pderiv_of_prime_2) :
    local_relation_bound := by
  intro K κ μ σ _ _ _ _ _ z t rel q f hind hint hclosed exists_det_difference_representation hq hle hf hcomap
  classical
  haveI := hq
  set φ : MvPolynomial κ ℚ →+* q.ResidueField := algebraMap _ _ with h_loc_3056
  have hφ : ∀ x, φ x = 0 ↔ x ∈ q := fun x => Ideal.algebraMap_residueField_eq_zero
  haveI : CharZero q.ResidueField := charZero_of_injective_ringHom (φ.comp C).injective
  have h_inj_30 : Function.Injective t := hind.injective.of_comp
  obtain ⟨π, h_mem_657, hπ⟩ := hA K κ σ z t q f hind hint hclosed hq hle hf hcomap
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := hC σ f hf
  set r : μ → κ → q.ResidueField := fun i j => φ (pderiv j (map (Int.castRingHom ℚ) (rel i))) with hr
  let S : Submodule q.ResidueField (κ → q.ResidueField) :=
    { carrier := {v | ∀ i, ∑ j, r i j * v j = 0}
      add_mem' := fun {a b} ha hb i => by
        simp only [Set.mem_setOf_eq] at ha hb
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha i, hb i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun c a ha i => by
        simp only [Set.mem_setOf_eq] at ha
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ha i, mul_zero] }
  have hlo_136 : Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ≤ q := by
    rw [← exists_det_difference_representation]; exact hle
  have h_loc_5765 : ∀ v ∈ S, ∀ a ∈ RingHom.ker (aeval (R := ℚ) z), directional_eval φ v a = 0 := by
    intro v wed_100 a ha
    rw [exists_det_difference_representation] at ha
    refine directional_eval_zero_of_mem_span φ v hφ _ ?_ hlo_136 ha
    rintro _ ⟨i, rfl⟩
    exact wed_100 i
  have norm_kernel_mul_le : ∀ a ∈ q, ∃ c, ∀ v ∈ S, directional_eval φ v a = c * directional_eval φ v π := by
    intro a ha
    obtain ⟨s, hs, b, qua_113⟩ := hπ a ha
    have hs0 : φ s ≠ 0 := fun h => hs ((hφ s).1 h)
    refine ⟨φ b / φ s, fun v wed_100 => ?_⟩
    have h0 := h_loc_5765 v wed_100 _ qua_113
    rw [directional_eval_sub, directional_eval_mul, directional_eval_mul, (hφ a).2 ha, (hφ π).2 h_mem_657] at h0
    field_simp
    linear_combination h0
  have hfq : rename t f ∈ q := by
    have : f ∈ q.comap (rename t) := hcomap ▸ Ideal.mem_span_singleton_self f
    exact this
  obtain ⟨c, hc⟩ := norm_kernel_mul_le _ hfq
  let Ψ : (κ → q.ResidueField) →ₗ[q.ResidueField] (Option σ → q.ResidueField) :=
    { toFun := fun v o => o.elim (directional_eval φ v π) (fun j => v (t j))
      map_add' := fun a b => by
        funext o; cases o <;> simp [directional_eval, mul_add, Finset.sum_add_distrib]
      map_smul' := fun x a => by
        funext o; cases o <;> simp [directional_eval, Finset.mul_sum, mul_left_comm] }
  let ℓ : (Option σ → q.ResidueField) →ₗ[q.ResidueField] q.ResidueField :=
    { toFun := fun w => ∑ j, φ (rename t (pderiv j f)) * w (some j) - c * w none
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun x a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring }
  have h_loc_2541 : ∀ v ∈ S, ℓ (Ψ v) = 0 := by
    intro v wed_100
    show ∑ j, φ (rename t (pderiv j f)) * v (t j) - c * directional_eval φ v π = 0
    rw [← directional_eval_rename_1, hc v wed_100, sub_self]
  have hinj : ∀ v ∈ S, Ψ v = 0 → v = 0 := by
    intro v wed_100 h0
    have uniformizer_ne_zero_1 : directional_eval φ v π = 0 := congr_fun h0 none
    have exc_101 : ∀ j, v (t j) = 0 := fun j => congr_fun h0 (some j)
    have tan_101 : ∀ a ∈ q, directional_eval φ v a = 0 := fun a ha => by
      obtain ⟨c', hc'⟩ := norm_kernel_mul_le a ha
      rw [hc' v wed_100, uniformizer_ne_zero_1, mul_zero]
    have h_loc_25116 : ∀ g, directional_eval φ v (rename t g) = 0 := fun g => by
      rw [directional_eval_rename_1]; simp [exc_101]
    funext k
    obtain ⟨G, h_measurable_43, h_loc_3456⟩ := exists_monic_relation_over_generators z t hind k (hint k)
    set ρ := (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom with hρ
    have h_lt_377 : (G.map (φ.comp ρ)).eval (φ (X k)) = 0 := by
      rw [← map_eval_map]; exact (hφ _).2 (hle (RingHom.mem_ker.2 h_loc_3456))
    obtain ⟨H, h_ne_zero_173, hle_101⟩ := exists_approximate_root (φ.comp ρ) (φ (X k)) G (h_measurable_43.map _).ne_zero h_lt_377
    have hd := directional_eval_polynomial_chain φ v ρ (fun g => h_loc_25116 g) (X k) H
    have h_mem_1174 : (H.map ρ).eval (X k) ∈ q := (hφ _).1 (by rw [map_eval_map]; exact h_ne_zero_173)
    have eva_108 : φ ((H.map ρ).derivative.eval (X k)) ≠ 0 := by
      rw [Polynomial.derivative_map, map_eval_map]; exact hle_101
    rw [tan_101 _ h_mem_1174, directional_eval_variable] at hd
    exact (mul_eq_zero.1 hd.symm).resolve_left eva_108
  have hdim : finrank q.ResidueField S ≤ card σ := by
    let h_loc_947 := Ψ.domRestrict S
    have h_inj_41 : Function.Injective h_loc_947 := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (hinj w.1 w.2 hw)
    have hrange : LinearMap.range h_loc_947 ≤ LinearMap.ker ℓ := by
      rintro _ ⟨w, rfl⟩
      exact h_loc_2541 w.1 w.2
    have hlt : LinearMap.ker ℓ ≠ ⊤ := by
      intro h
      have hmem : (Pi.single (some eventually_eq_of_equal_invariants) 1 : Option σ → q.ResidueField) ∈ LinearMap.ker ℓ := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      have com_102 : ℓ (Pi.single (some eventually_eq_of_equal_invariants) 1) = φ (rename t (pderiv eventually_eq_of_equal_invariants f)) := by
        show ∑ j, φ (rename t (pderiv j f)) * (Pi.single (some eventually_eq_of_equal_invariants) 1 : Option σ → q.ResidueField) (some j) -
          c * (Pi.single (some eventually_eq_of_equal_invariants) 1 : Option σ → q.ResidueField) none = _
        rw [Finset.sum_eq_single eventually_eq_of_equal_invariants (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
        simp
      rw [com_102, hφ] at hmem
      apply hj0
      have : pderiv eventually_eq_of_equal_invariants f ∈ q.comap (rename t) := hmem
      rw [hcomap, Ideal.mem_span_singleton] at this
      exact this
    have h1 := LinearMap.finrank_range_of_inj h_inj_41
    have h2 := Submodule.finrank_mono hrange
    have h3 := Submodule.finrank_lt hlt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at h3
    omega
  obtain ⟨B, e, hcard, dif_105⟩ := hB q.ResidueField κ μ r (card σ) S
    (Fintype.card_le_of_injective t h_inj_30) (fun v wed_100 => wed_100) hdim
  refine ⟨B, e, hcard, fun hmem => dif_105 ?_⟩
  have h := (hφ _).2 hmem
  rw [RingHom.map_det] at h
  refine Eq.trans ?_ h
  congr 1
  ext i j
  simp only [r, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, pderiv_map]
  congr 1
  exact (aeval_vars_eq_map _).symm

end w_arith.AbelianHeights_1.GradedOperatorExpansion.local_relation_bound
