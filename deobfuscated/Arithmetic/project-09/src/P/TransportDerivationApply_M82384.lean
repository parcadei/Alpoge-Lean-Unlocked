import P.ExistsGeometricBoundOfGenerators_M55803
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.Integral

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial Module w_arith.V.SchemeSetting_1

namespace field_equiv_invariance

theorem integral_mem_valuation_subring_2 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : IsIntegral ℚ x) : x ∈ O := by
  obtain ⟨⟨m, hm⟩, h_le_8669⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hx
  have h1 : IsIntegral O ((m : K) * x) := by
    have := h_le_8669.tower_top (A := O)
    simpa [Submonoid.smul_def, zsmul_eq_mul] using this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hm
  have hx' : x = ((m : K) * x) * (((m : ℚ)⁻¹ : ℚ) : K) := by
    push_cast
    field_simp
  rw [hx', ← hz]
  exact mul_mem z.2 (hO _)

theorem projective_valuation_of_positive_dimension (hT : bombieri_lang_conjecture_17) (hD : bombieri_lang_condition_4)
    (hF : bombieri_lang_conjecture_15) (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (n : ℕ) (hK : HasTrdeg_1 k K n) (hG : 0 < n → field_extension_degree_condition_1 k K n) :
    projective_valuation_matrix_condition K := by
  intro n' δ hn'
  obtain ⟨δ₀⟩ := hD K n (hT k K n hK)
  have hnn : n' = n := Fin.equiv_iff_eq.mp ⟨δ.indexEquiv δ₀⟩
  subst hnn
  obtain ⟨-, m, ω, ⟨h_loc_968, g, hg, h_le_6218⟩, hreg⟩ := hG hn'
  obtain ⟨ev, hinj, exi_115⟩ := hF k K n' m δ
  have h0 : ev (ω 0) ≠ 0 := fun h => h_loc_968 (hinj (h.trans (map_zero ev).symm))
  refine ⟨m, fun i => ev (ω i), ?_, ?_⟩
  · have h_loc_12721 : (fun i : Fin n' => ev (ω i.succ) / ev (ω 0)) = g := by
      funext i
      rw [h_le_6218, map_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]
    rw [h_loc_12721]
    exact hg.restrictScalars (algebraMap ℚ k).injective
  · intro i O hO
    have hk : ∀ a : k, algebraMap k K a ∈ O := fun a =>
      integral_mem_valuation_subring_2 O hO (by
        simpa using (Algebra.IsIntegral.isIntegral (R := ℚ) a).map (IsScalarTower.toAlgHom ℚ k K))
    obtain ⟨t, c, z, hc, hz, h_loc_5128⟩ := hreg i O hk
    simp only [h_loc_5128, map_sum, map_smul, exi_115]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hmem : (∏ e, (Matrix.of fun i j => δ j (z a e i)).det) ∈
        Submodule.span O {w | ∃ z : Fin m → Fin n' → O, w = ∏ e, complement_jacobian δ fun a => z e a} :=
      Submodule.subset_span ⟨fun e b => ⟨z a e b, hz a e b⟩, rfl⟩
    have := Submodule.smul_mem _ (⟨c a, hc a⟩ : O) hmem
    simpa [Algebra.smul_def] using this


variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

def pullback_derivation (e : K ≃+* L) (D : Derivation ℚ L L) : Derivation ℚ K K where
  toFun x := e.symm (D (e x))
  map_add' x y := by simp
  map_smul' q x := by simp [map_rat_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul]

theorem transport_derivation_apply_1 (e : K ≃+* L) (D : Derivation ℚ L L) (x : K) :
    pullback_derivation e D x = e.symm (D (e x)) := rfl

theorem transport_derivation_symm_cancel (e : K ≃+* L) (D : Derivation ℚ K K) :
    pullback_derivation e (pullback_derivation e.symm D) = D := by
  ext x
  simp [transport_derivation_apply_1]

theorem transport_derivation_sum_smul (e : K ≃+* L) {n : ℕ} (c : Fin n → L) (D : Fin n → Derivation ℚ L L) :
    pullback_derivation e (∑ i, c i • D i) = ∑ i, e.symm (c i) • pullback_derivation e (D i) := by
  ext x
  simp [transport_derivation_apply_1, map_sum, smul_eq_mul]

def transport_derivation_basis (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) :
    Basis (Fin n) K (Derivation ℚ K K) :=
  Basis.mk (v := fun j => pullback_derivation e (δ j))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hL : ∑ j, e (g j) • δ j = 0 := by
        ext y
        have := congrArg (fun D : Derivation ℚ K K => e (D (e.symm y))) hg
        simpa [transport_derivation_apply_1, Derivation.coe_sum_linearMap, map_sum, smul_eq_mul] using this
      have := Fintype.linearIndependent_iff.mp δ.linearIndependent _ hL i
      simpa using this)
    (by
      rintro D -
      have h := δ.sum_repr (pullback_derivation e.symm D)
      rw [← transport_derivation_symm_cancel e D, ← h, transport_derivation_sum_smul]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

theorem transport_derivation_family_apply (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) (j : Fin n)
    (x : K) : transport_derivation_basis e δ j x = e.symm (δ j (e x)) := by
  simp [transport_derivation_basis, transport_derivation_apply_1]

theorem map_complement_jacobian_1 (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L))
    (z : Fin n → K) : e (complement_jacobian (transport_derivation_basis e δ) z) = complement_jacobian δ fun a => e (z a) := by
  have h : (Matrix.of fun i j => transport_derivation_basis e δ j (z i)) =
      (e.symm : L →+* K).mapMatrix (Matrix.of fun i j => δ j (e (z i))) := by
    ext i j
    simp [transport_derivation_family_apply]
  simp only [complement_jacobian]
  rw [h, ← RingHom.map_det]
  simp

theorem projective_valuation_of_equiv (e : K ≃+* L) (hK : projective_valuation_matrix_condition K) : projective_valuation_matrix_condition L := by
  intro n δ hn
  obtain ⟨m, f, hind, hlo_136⟩ := hK n (transport_derivation_basis e δ) hn
  refine ⟨m, fun i => e (f i), ?_, ?_⟩
  · convert hind.map' (f := (e : K →+* L).toRatAlgHom) e.injective using 1
    funext i
    simp [map_div₀]
  · intro i O hO
    have h_loc_12522 : ∀ q : ℚ, (q : K) ∈ O.comap (e : K →+* L) := fun q => by
      simpa [ValuationSubring.mem_comap] using hO q
    refine Submodule.span_induction
      (p := fun x _ => e x ∈ Submodule.span O
        {w | ∃ z : Fin m → Fin n → O, w = ∏ e, complement_jacobian δ fun a => z e a}) ?_ ?_ ?_ ?_
      (hlo_136 i _ h_loc_12522)
    · rintro _ ⟨z, rfl⟩
      refine Submodule.subset_span ⟨fun b a => ⟨e (z b a), ValuationSubring.mem_comap.mp (z b a).2⟩, ?_⟩
      simp [map_prod, map_complement_jacobian_1]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have h := Submodule.smul_mem _ (⟨e a, ValuationSubring.mem_comap.mp a.2⟩ : O) hx
      simpa [Algebra.smul_def] using h

end field_equiv_invariance

theorem field_equiv_invariance_holds : field_equiv_invariance := by
  intro hT hD hF
  refine ⟨?_, ?_⟩
  · intro k K _ _ _ _ _ n hK hG
    exact field_equiv_invariance.projective_valuation_of_positive_dimension hT hD hF k K n hK hG
  · intro K L _ _ _ _ e hK
    exact field_equiv_invariance.projective_valuation_of_equiv e hK

end w_arith.SearchHeights_1
