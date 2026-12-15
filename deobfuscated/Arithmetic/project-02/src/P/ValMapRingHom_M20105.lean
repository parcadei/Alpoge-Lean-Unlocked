import P.RationalAdjointSpan_M74189
noncomputable section
namespace w_arith.EffectiveForm_1.MvPolynomialEvalHom
open MvPolynomial V.SchemeSetting_1 SearchHeights_1

theorem exists_common_field_model {ι K K' : Type} [Field K] [Field K'] (w : ι → K) (w' : ι → K') (h : EffectiveForm_1.SamePowerClasses w w') :
    ∃ (K0 : Type) (_ : Field K0) (φ : K0 →+* K) (ψ : K0 →+* K') (g : ι → K0), φ ∘ g = w ∧ ψ ∘ g = w' := by
  let f : MvPolynomial ι ℤ →+* K := (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom
  let I := RingHom.ker f
  have hI : ∀ q ∈ I, (aeval w' : MvPolynomial ι ℤ →ₐ[ℤ] K').toRingHom q = 0 := fun q hq =>
    (h q).1 (RingHom.mem_ker.1 hq)
  let derivation_coordinate_eq_sum : MvPolynomial ι ℤ ⧸ I →+* K := RingHom.kerLift f
  have h1 : Function.Injective derivation_coordinate_eq_sum := RingHom.kerLift_injective f
  let deriv_eq_sub_base_value : MvPolynomial ι ℤ ⧸ I →+* K' := Ideal.Quotient.lift I _ hI
  have h2 : Function.Injective deriv_eq_sub_base_value := by
    refine (injective_iff_map_eq_zero deriv_eq_sub_base_value).2 fun a ha => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hq : aeval w' q = 0 := ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h q).2 hq))
  let _ : IsDomain (MvPolynomial ι ℤ ⧸ I) := h1.isDomain derivation_coordinate_eq_sum
  refine ⟨FractionRing (MvPolynomial ι ℤ ⧸ I), inferInstance, IsFractionRing.lift h1, IsFractionRing.lift h2,
    fun i => algebraMap _ _ (Ideal.Quotient.mk I (X i)), ?_, ?_⟩
  · funext i
    show IsFractionRing.lift h1 (algebraMap _ _ (Ideal.Quotient.mk I (X i))) = w i
    rw [IsFractionRing.lift_algebraMap]
    exact (RingHom.kerLift_mk f (X i)).trans (aeval_X w i)
  · funext i
    show IsFractionRing.lift h2 (algebraMap _ _ (Ideal.Quotient.mk I (X i))) = w' i
    rw [IsFractionRing.lift_algebraMap]
    exact (Ideal.Quotient.lift_mk I _ hI).trans (aeval_X w' i)

theorem val_map_ring_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : Sea_100) :
    φ (p.val x) = p.val (φ ∘ x) := by
  unfold Sea_100.val
  rw [map_list_sum]
  simp [List.map_map, map_list_prod, Function.comp_def, apply_ite]

theorem map_inverse_spectral_bound {R S : Type} (φ : R → S) (a : R) (x : ℕ → R) : φ ∘ bound_of_adjoint_spectral_condition a x = bound_of_adjoint_spectral_condition (φ a) (φ ∘ x) := by
  funext i
  cases i <;> rfl

theorem aeval_map_equiv {ι R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a : ι → R) (q : MvPolynomial ι ℤ) :
    aeval (φ ∘ a) q = φ (aeval a q) := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left, Function.comp_def]
  congr 1
  exact RingHom.ext_int _ _

def polynomial_jet_condition {k : Type} [Field k] (r n N : ℕ) (x γ : ℕ → k) (τ f : k) : Prop :=
  ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨ EffectiveForm_1.ValuationOperatorBounds N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else EffectiveForm_1.mat_100 r x u / x (2 * l + 1)

theorem relation_iff_exists_nonzero {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (n N : ℕ) (γ : ℕ → k) (τ : k) :
    EffectiveForm_1.coefficient_sequence_condition r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ polynomial_jet_condition r n N x γ τ f := Iff.rfl

theorem polynomial_jet_condition_map_iff (intermediate_field_matrix_condition_8 : EffectiveForm_1.ValuationBoundMonotonicity) {k k' : Type} [Field k] [Field k'] (φ : k →+* k') (r n N : ℕ)
    (x γ : ℕ → k) (τ f : k) : polynomial_jet_condition r n N (φ ∘ x) (φ ∘ γ) (φ τ) (φ f) ↔ polynomial_jet_condition r n N x γ τ f := by
  have key : ∀ l i e : ℕ, ((φ ∘ x) (2 * l + 1) = 0 ∨ EffectiveForm_1.ValuationOperatorBounds N (φ f * (φ ∘ x) (2 * i) ^ n * φ τ ^ e /
      (φ ∘ x) (2 * l + 1) ^ n) fun u => if u % 2 = 0 then (φ ∘ γ) (u / 2) else
        EffectiveForm_1.mat_100 r (φ ∘ x) u / (φ ∘ x) (2 * l + 1)) ↔ (x (2 * l + 1) = 0 ∨ EffectiveForm_1.ValuationOperatorBounds N
          (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u => if u % 2 = 0 then γ (u / 2) else
            EffectiveForm_1.mat_100 r x u / x (2 * l + 1)) := by
    intro l i e
    have hy : φ f * (φ ∘ x) (2 * i) ^ n * φ τ ^ e / (φ ∘ x) (2 * l + 1) ^ n =
        φ (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) := by simp [map_div₀]
    have hz : (fun u => if u % 2 = 0 then (φ ∘ γ) (u / 2) else EffectiveForm_1.mat_100 r (φ ∘ x) u / (φ ∘ x) (2 * l + 1)) =
        φ ∘ fun u => if u % 2 = 0 then γ (u / 2) else EffectiveForm_1.mat_100 r x u / x (2 * l + 1) := by
      funext u
      simp only [Function.comp_apply, EffectiveForm_1.mat_100]
      split_ifs <;> simp [map_div₀]
    rw [hy, hz, intermediate_field_matrix_condition_8.map, Function.comp_apply, map_eq_zero]
  unfold polynomial_jet_condition
  simp only [key]

theorem effective_bound_mono (intermediate_field_matrix_condition_8 : EffectiveForm_1.ValuationBoundMonotonicity) {k : Type} [Field k] {r n N N' : ℕ} {x γ : ℕ → k} {τ : k} (h : N ≤ N')
    (hn : EffectiveForm_1.coefficient_sequence_condition r x n N γ τ) : EffectiveForm_1.coefficient_sequence_condition r x n N' γ τ := by
  obtain ⟨f, hf, hb⟩ := hn
  exact ⟨f, hf, fun l hl i hi e he => (hb l hl i hi e he).imp_right (intermediate_field_matrix_condition_8.mono h)⟩

theorem projective_condition_iff (E : List Sea_100) (r : ℕ) (x : ℕ → ℂ) : EffectiveForm_1.Proj E r (EffectiveForm_1.mat_100 r x) ↔ EffectiveForm_1.Proj E r x := by
  show (∃ y, _) ↔ ∃ y, _
  refine exists_congr fun y => ?_
  have e : (fun i => if i < 2 * r then EffectiveForm_1.mat_100 r x i else y i) = fun i => if i < 2 * r then x i else y i := by
    funext i
    unfold EffectiveForm_1.mat_100
    split_ifs <;> rfl
  rw [e]

end w_arith.EffectiveForm_1.MvPolynomialEvalHom
