import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

namespace exists_larger_index

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def conj {R : Type} [Field R] (σ : R ≃+* R) (a : Derivation ℤ R R) : Derivation ℤ R R :=
  Derivation.mk'
    { toFun := fun f => σ (a (σ.symm f))
      map_add' := fun f g => by simp
      map_smul' := fun n f => by simp }
    (fun f g => by simp [Derivation.leibniz, smul_eq_mul])

theorem conj_apply_1 {R : Type} [Field R] (σ : R ≃+* R) (a : Derivation ℤ R R) (f : R) :
    conj σ a f = σ (a (σ.symm f)) := rfl

theorem derivation_eq_zero_of_vanish_on_generators [IsCurveFunctionField Ω F] (k : NormalLevelSubgroup) {t : Ω} (hb : TrivialPolynomialReduction L t) (D : Derivation ℤ Ω Ω)
    (hL : ∀ c : L, D (algebraMap L Ω c) = 0) (ht : D t = 0) : D = 0 := by
  let K : IntermediateField L Ω :=
    { carrier := {c | D c = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        simp [Derivation.leibniz, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by simp [ha, hb]
      zero_mem' := by simp
      algebraMap_mem' := hL
      inv_mem' := fun a (ha : D a = 0) => by
        show D a⁻¹ = 0
        by_cases h0 : a = 0
        · simp [h0]
        · have h1 := D.leibniz a a⁻¹
          rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero, ha, smul_zero, add_zero, smul_eq_mul] at h1
          exact (mul_eq_zero.1 h1.symm).resolve_left h0 }
  have hle : L⟮t⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.2 ht
  have : CharZero Ω := IsCurveFunctionField.field_identity_eq F
  have : Algebra.IsAlgebraic L⟮t⟯ Ω := hb.alg
  obtain ⟨A, -, hA⟩ := k.has_100.algebraic_field_condition_2 L⟮t⟯ Ω 0
  have h1 := hA D fun c => by simpa using (show D c.1 = 0 from hle c.2)
  have h2 := hA 0 fun c => by simp
  exact h1.trans h2.symm

theorem automorphism_fixes_simple_extension {t : Ω} (N : IterateUpperBound L t) (γ : Ω ≃ₐ[N.1] Ω) {c : Ω} (hc : c ∈ L⟮t⟯) : γ c = c :=
  γ.commutes ⟨c, N.1.algebraMap_mem ⟨c, hc⟩⟩

theorem derivation_conj_eq [IsCurveFunctionField Ω F] (k : NormalLevelSubgroup) {t : Ω} (hb : TrivialPolynomialReduction L t) (d : Derivation ℤ Ω Ω) (hd : d t = 1)
    (hL : ∀ c : L, d (algebraMap L Ω c) = 0) (γ : Ω ≃+* Ω) (hγ : ∀ c ∈ L⟮t⟯, γ c = c) : conj γ d = d := by
  have hs : ∀ c ∈ L⟮t⟯, γ.symm c = c := fun c hc => by
    conv_lhs => rw [← hγ c hc]
    exact γ.symm_apply_apply c
  have h0 := derivation_eq_zero_of_vanish_on_generators (F := F) k hb (conj γ d - d) (fun c => by
      have hc := IntermediateField.algebraMap_mem L⟮t⟯ c
      simp [conj_apply_1, hs _ hc, hL])
    (by
      have hc := IntermediateField.mem_adjoin_simple_self L t
      simp [conj_apply_1, hs _ hc, hd])
  exact sub_eq_zero.1 h0

theorem reduction_lift_conjugation [IsCurveFunctionField Ω F] (k : NormalLevelSubgroup) {t : Ω} (hb : TrivialPolynomialReduction L t) (X : Frame Ω F) (a : Derivation ℤ F F)
    (d : Derivation ℤ Ω Ω) (hd : d t = 1) (hL : ∀ c : L, d (algebraMap L Ω c) = 0) (hda : CompatibleReductionLift d a)
    (σ : F ≃+* F) (γ : Ω ≃+* Ω) (hγ : ∀ c ∈ L⟮t⟯, γ c = c)
    (hσ : ∀ c, σ (algebraMap Ω F c) = algebraMap Ω F (γ c)) (hx : σ X.x = X.x) (hax : σ (a X.x) = a X.x)
    (f : F) : a (σ f) = σ (a f) := by
  have h_ne_94 := derivation_conj_eq (F := F) k hb d hd hL γ hγ
  have hsx : σ.symm X.x = X.x := by
    conv_lhs => rw [← hx]
    exact σ.symm_apply_apply _
  have aev_102 : ∀ c, σ.symm (algebraMap Ω F c) = algebraMap Ω F (γ.symm c) := fun c => by
    apply σ.injective
    rw [σ.apply_symm_apply, hσ, γ.apply_symm_apply]
  have hlift : CompatibleReductionLift d (conj σ a) := fun c => by
    rw [conj_apply_1, aev_102, hda, hσ, ← conj_apply_1, h_ne_94]
  have com_102 : conj σ a X.x = a X.x := by rw [conj_apply_1, hsx, hax]
  obtain ⟨_, -, huniq⟩ := (k.pairing Ω F X).1 d (a X.x)
  have he : conj σ a = a := (huniq _ ⟨hlift, com_102⟩).trans (huniq _ ⟨hda, rfl⟩).symm
  calc a (σ f) = conj σ a (σ f) := by rw [he]
    _ = σ (a f) := by rw [conj_apply_1, σ.symm_apply_apply]

end exists_larger_index

open exists_larger_index in
theorem matrix_valuation_extension : valued_field_extension_condition_5 := by
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE N₀
  obtain ⟨C, hC⟩ := k.family L Ω F t hb E.X
  obtain ⟨d, hd, h_le_6417, hda⟩ := hE.lift
  choose Nf h_loc_23878 using C.cont
  let S : Finset F := insert (E.a E.X.x) (Finset.univ.image E.h ∪ E.l)
  let A : Finset Ω := Finset.univ.image E.κ ∪ Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2
  obtain ⟨N, h0, hs, hA, -⟩ := exists_projective_data_at_blowup_stage (k.valuation_matrix_of_block_normal_form hb) (insert none (S.image some))
    (fun o => o.elim C.N Nf) N₀ A
  have h_le_1955 : C.N.1 ≤ N.1 := hs none (Finset.mem_insert_self _ _)
  have hfN : ∀ f ∈ S, (Nf f).1 ≤ N.1 := fun f hf =>
    hs (some f) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf))
  have hfix : ∀ (γ : Ω ≃ₐ[N.1] Ω), ∀ f ∈ S, C.ρ (eventually_plane_integral_estimate h_le_1955 γ) f = f := fun γ f hf =>
    h_loc_23878 f _ fun a ha => γ.commutes ⟨a, hfN f hf ha⟩
  let j : (Ω ≃ₐ[N.1] Ω) → SemilinearFieldEquiv Ω F F := fun γ =>
    ⟨C.ρ (eventually_plane_integral_estimate h_le_1955 γ), γ.toRingEquiv, fun c => C.map_aeval_eq_aeval_map_of_compatible _ c⟩
  refine ⟨N, j, h0, ⟨fun γ c => rfl, fun γ => ?_, fun f => ?_, fun f => ⟨Nf f, fun γ γ' hγ => ?_⟩⟩⟩
  · have hγ : ∀ c ∈ L⟮t⟯, γ c = c := fun c hc => automorphism_fixes_simple_extension N γ hc
    have hx : C.ρ (eventually_plane_integral_estimate h_le_1955 γ) E.X.x = E.X.x := hC ▸ C.fix _
    have hax := hfix γ _ (Finset.mem_insert_self _ _)
    refine ⟨fun c => hγ _ (IntermediateField.algebraMap_mem _ c), hγ _ (IntermediateField.mem_adjoin_simple_self L t),
      hx, fun f => reduction_lift_conjugation k hb E.X E.a d hd h_le_6417 hda _ γ.toRingEquiv hγ (fun c => C.map_aeval_eq_aeval_map_of_compatible _ c) hx hax f,
      fun i => hfix γ _ ?_, fun i => γ.commutes ⟨_, hA _ ?_⟩, fun a i => γ.commutes ⟨_, hA _ ?_⟩,
      fun q hq => hfix γ q ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, i), Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hq)
  · have : eventually_plane_integral_estimate h_le_1955 (1 : Ω ≃ₐ[N.1] Ω) = 1 := AlgEquiv.ext fun _ => rfl
    show C.ρ (eventually_plane_integral_estimate h_le_1955 1) f = f
    rw [this, map_one]
    rfl
  · have hg' : C.ρ ((eventually_plane_integral_estimate h_le_1955 γ')⁻¹ * eventually_plane_integral_estimate h_le_1955 γ) f = f := h_loc_23878 f _ fun a ha => by
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, restrict_aut_apply, hγ a ha]
      exact (eventually_plane_integral_estimate h_le_1955 γ').symm_apply_apply a
    show C.ρ (eventually_plane_integral_estimate h_le_1955 γ) f = C.ρ (eventually_plane_integral_estimate h_le_1955 γ') f
    rw [← mul_inv_cancel_left (eventually_plane_integral_estimate h_le_1955 γ') (eventually_plane_integral_estimate h_le_1955 γ), map_mul, RingAut.mul_apply, hg']

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
