import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

namespace differentiability_holds_1

variable {N r n : ℕ}

theorem bijective_prod_of_basis_lifts (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (wed_100 : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) : Function.Bijective (A.prod B) := by
  choose v wed_100 using wed_100
  have hs : Function.Surjective (A.prod B) := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hA a
    refine ⟨x + ∑ i, (b i - B x i) • v i, ?_⟩
    have h1 : A (x + ∑ i, (b i - B x i) • v i) = a := by simp [map_sum, (wed_100 _).1, hx]
    have h2 : B (x + ∑ i, (b i - B x i) • v i) = b := by
      ext j
      simp [map_sum, (wed_100 _).2, Finset.sum_apply, Pi.single_apply]
    simp [h1, h2]
  refine ⟨?_, hs⟩
  have hr : Module.finrank ℂ (Fin N → ℂ) = Module.finrank ℂ ((Fin r → ℂ) × (Fin n → ℂ)) := by
    simp [Module.finrank_prod, hrn]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _))).mpr hs

theorem option_equiv_marked_label (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (wed_100 : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) :
    ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = A.prod B := by
  refine ⟨(LinearEquiv.ofBijective ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _)
    (bijective_prod_of_basis_lifts A B hrn hA wed_100)).toContinuousLinearEquiv, ?_⟩
  ext x : 1
  rfl

end differentiability_holds_1

theorem differentiability_holds_1 : differentiability_condition := by
  intro N r n F ζ y₀ W₀ hrn h_loc_19809 hy₀ hF hζ hsurj wed_100
  obtain ⟨Φ, h_arg_2180⟩ : ∃ Φ : (Fin N → ℂ) → (Fin r → ℂ) × (Fin n → ℂ), Φ = fun y => (F y, ζ y) :=
    ⟨_, rfl⟩
  have h_loc_5512 : ∀ y, Φ y = (F y, ζ y) := fun y => by rw [h_arg_2180]
  have h_loc_9895 : ContDiffOn ℂ 1 Φ W₀ := h_arg_2180 ▸ hF.prodMk hζ
  have h_mem_764 : ∀ y ∈ W₀, ContDiffAt ℂ 1 Φ y := fun y hy => h_loc_9895.contDiffAt (h_loc_19809.mem_nhds hy)
  have h_loc_7639 : ∀ y ∈ W₀, fderiv ℂ Φ y = (fderiv ℂ F y).prod (fderiv ℂ ζ y) := fun y hy => by
    rw [h_arg_2180]
    exact DifferentiableAt.fderiv_prodMk
      ((hF.contDiffAt (h_loc_19809.mem_nhds hy)).differentiableAt one_ne_zero)
      ((hζ.contDiffAt (h_loc_19809.mem_nhds hy)).differentiableAt one_ne_zero)
  obtain ⟨Φ', h_analytic_55⟩ : ∃ Φ' : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (Φ' : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ y₀ := by
    rw [h_loc_7639 y₀ hy₀]
    exact differentiability_holds_1.option_equiv_marked_label _ _ hrn hsurj wed_100
  have h_loc_3015 : HasFDerivAt Φ (Φ' : (Fin N → ℂ) →L[ℂ] _) y₀ := by
    rw [h_analytic_55]
    exact ((h_mem_764 y₀ hy₀).differentiableAt one_ne_zero).hasFDerivAt
  set e := (h_mem_764 y₀ hy₀).toOpenPartialHomeomorph Φ h_loc_3015 one_ne_zero with h_arg_13085
  have he : (e : (Fin N → ℂ) → _) = Φ := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  set W := e.source ∩ (W₀ ∩ fderiv ℂ Φ ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap
      (M₁ := Fin N → ℂ) (M₂ := (Fin r → ℂ) × (Fin n → ℂ)) (σ₁₂ := RingHom.id ℂ))) with h_arg_5154
  have h_loc_22970 : IsOpen W := e.open_source.inter
    ((h_loc_9895.continuousOn_fderiv_of_isOpen h_loc_19809 le_rfl).isOpen_inter_preimage h_loc_19809
      ContinuousLinearEquiv.isOpen)
  set U := (fun w : Fin n → ℂ => ((0 : Fin r → ℂ), w)) ⁻¹' (e.target ∩ e.symm ⁻¹' W)
    with h_arg_9403
  have hUo : IsOpen U :=
    (e.isOpen_inter_preimage_symm h_loc_22970).preimage (continuous_const.prodMk continuous_id)
  have hfd : ∀ w ∈ U, ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ (e.symm (0, w)) ∧
      HasFDerivAt e (E : (Fin N → ℂ) →L[ℂ] _) (e.symm (0, w)) := by
    intro w hw
    obtain ⟨E, hE⟩ := hw.2.2.2
    refine ⟨E, hE, ?_⟩
    rw [he, hE]
    exact ((h_mem_764 _ hw.2.2.1).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨U, W, fun w => e.symm (0, w), hUo, h_loc_22970,
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hy₀, Φ', h_analytic_55⟩,
    fun y hy => hy.2.1, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨E, -, hE⟩ := hfd w hw
    have hc : ContDiffAt ℂ 1 e (e.symm (0, w)) := by rw [he]; exact h_mem_764 _ hw.2.2.1
    exact ((e.contDiffAt_symm hw.1 hE hc).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro y hy h_lt_369
    have h_loc_17223 : e y = (0, ζ y) := by rw [he, h_loc_5512, h_lt_369]
    refine ⟨ζ y, ?_, ?_⟩
    · show (0, ζ y) ∈ e.target ∧ e.symm (0, ζ y) ∈ W
      rw [← h_loc_17223, e.left_inv hy.1]
      exact ⟨e.map_source hy.1, hy⟩
    · show e.symm (0, ζ y) = y
      rw [← h_loc_17223, e.left_inv hy.1]
  · intro w hw
    have h1 := e.right_inv hw.1
    rw [he, h_loc_5512] at h1
    obtain ⟨h_loc_18094, h_arg_9924⟩ := Prod.mk.inj h1
    refine ⟨hw.2, h_loc_18094, h_arg_9924, ?_⟩
    intro u v h_loc_15202 h_loc_16783
    obtain ⟨E, h_arg_7008, hE⟩ := hfd w hw
    have hψ : HasFDerivAt (fun w : Fin n → ℂ => e.symm (0, w))
        ((E.symm : ((Fin r → ℂ) × (Fin n → ℂ)) →L[ℂ] (Fin N → ℂ)).comp
          ((0 : (Fin n → ℂ) →L[ℂ] (Fin r → ℂ)).prod (ContinuousLinearMap.id ℂ _))) w :=
      (e.hasFDerivAt_symm hw.1 hE).comp w ((hasFDerivAt_const 0 w).prodMk (hasFDerivAt_id w))
    rw [hψ.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have h_loc_24243 : E v = (E : (Fin N → ℂ) →L[ℂ] _) v := rfl
    rw [h_loc_24243, h_arg_7008, h_loc_7639 _ hw.2.2.1, ContinuousLinearMap.prod_apply, h_loc_15202, h_loc_16783]

end w_arith.uniform_bombieri_lang
