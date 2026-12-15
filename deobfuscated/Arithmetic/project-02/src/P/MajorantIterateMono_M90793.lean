module
public import P.NumberFieldPolynomialCondition_M04412
public import P.MemBinaryPadicWeightFiltrationOfLe_M02223

@[expose] public section

namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.V.ArithmeticReduction w_arith.V.local_taylor_congruence

variable {G : ℕ → ℕ}

private theorem le_of_le_one_of_le_sq (hG : Num_100 G) {x b : ℕ} (h : x ≤ (b + 2) ^ 2) : x ≤ G b :=
  h.trans <| (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem maj_100 (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun x => show x ≤ G x from le_of_le_one_of_le_sq hG (by nlinarith)) hij b

theorem paired_lift_criterion_holds : paired_lift_criterion := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', h_le_8300, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have h_le_2656 : D' ≤ G^[2] (g + n) :=
    h_le_8300.trans (hL.1.1 (le_of_le_one_of_le_sq hL.1 (by nlinarith)))
  refine ⟨D', h_le_2656.trans ((maj_100 hL.1 (by norm_num) _).trans (hL.2 _)), fun k a => ?_⟩
  obtain ⟨e₀, h_arg_14179, he₀⟩ := elim s n (a * k) hn
  have h_le_2199 : e₀ ≤ G^[2] (g + n + k + a) :=
    h_arg_14179.trans (hL.1.1 (le_of_le_one_of_le_sq hL.1 (by nlinarith)))
  have hsum : a * k + D' ≤ G^[3] (g + n + k + a) := by
    have hak : a * k ≤ G (g + n + k + a) := le_of_le_one_of_le_sq hL.1 (by nlinarith)
    replace hak : a * k ≤ G^[2] (g + n + k + a) :=
      hak.trans (hL.1.1 (le_of_le_one_of_le_sq hL.1 (by nlinarith)))
    have h_le_4392 : D' ≤ G^[2] (g + n + k + a) := h_le_2656.trans ((hL.1.1.iterate 2) (by omega))
    rw [Function.iterate_succ_apply']
    exact le_of_le_one_of_le_sq hL.1 (by nlinarith)
  refine ⟨max e₀ (a * k + D'), ?_, fun p _ hp c hc Q₀ h_monic_37 hk => ?_⟩
  · exact (max_le (h_le_2199.trans (maj_100 hL.1 (by norm_num) _)) hsum).trans
      ((maj_100 hL.1 (by norm_num) _).trans (hL.2 _))
  obtain ⟨m, J, A, h, hh, exists_weighted_homogeneous_monic_relation, h_loc_16210, hme_112⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp)
    (PrimeLocalAnalysis.padic_matrix_set_transform p) (Q₀ ^ a) (pow_ne_zero a h_monic_37) (pow_mem_weight_filtration_2 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, exists_weighted_homogeneous_monic_relation.trans (le_max_left _ _), h_loc_16210, fun i =>
    ⟨mem_binary_padic_weight_filtration_of_le (hme_112 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a)
    (R₀ ^ a) (pow_mem_weight_filtration_2 hR₀ a) (projective_image_polynomial_criterion 𝓜 κ hF a) (J i) (hme_112 i).1
  exact ⟨R', mem_binary_padic_weight_filtration_of_le hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end w_arith.V.EffectiveForm_1.FiniteIndexData
