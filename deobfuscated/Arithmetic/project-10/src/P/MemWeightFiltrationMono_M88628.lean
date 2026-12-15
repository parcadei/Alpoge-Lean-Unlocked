module
public import P.VanishingOfOppositeLinearForms_M23309
public import P.FieldValuedPoint_M53298

@[expose] public section

noncomputable section
namespace w_arith.V.DifferentialHypotheses
open w_arith Ari_102.Pri_101.PolynomialElimination_2

theorem mem_weight_filtration_mono_2 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {a b : ℝ} (h : a ≤ b) :
    weight_filtration_1 p dep K ω a ≤ weight_filtration_1 p dep K ω b := by
  intro f hf
  rw [weight_filtration_1, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
  exact fun m hm => (show finrank_adjoin_le_card_of_galois_labels p ω m ≤ a from hf hm).trans h

theorem null_of_index_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → Pol_101 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ U j := by
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 hk
  have h0 : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r :=
    Submodule.map_mono (inf_le_inf_left _ (mem_weight_filtration_mono_2 p _ K 1 hk'))
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf_right _ (mem_weight_filtration_mono_2 p _ K 1 hk'))
      (iInf_mono fun f => Submodule.mul_le.2 fun a ha b hb =>
        Submodule.mul_mem_mul (sup_le_sup (sup_le_sup le_rfl h0) ih ha) (mem_weight_filtration_mono_2 p _ K 1 hk' hb)))

theorem uniform_parameter_bounds_mono {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k k' J₀ Q : ℕ} (hk : 0 < k)
    (h_le_515 : k ≤ k') (h : uniform_parameter_bounds d ι κ n s k' J₀ Q) : uniform_parameter_bounds d ι κ n s k J₀ Q := by
  intro F _ _ hF J z ρ u g τ γ M blo_104 hD hz hρ hu hM hMk
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 h_le_515
  have h_loc_16021 : 0 ≤ J := le_trans (Nat.cast_nonneg _) blo_104
  have hinv : 1 / (k' : ℝ) ≤ 1 / k := one_div_le_one_div_of_le (Nat.cast_pos.2 hk) hk'
  obtain ⟨p, hp, σ, h1, h2, h3, h4⟩ := h F hF J z ρ u g τ γ M blo_104 hD hz
    (fun i => ⟨(hρ i).1.trans h_le_515, (hρ i).2⟩)
    (fun j hj => ⟨(hu j hj).1.trans h_le_515, (hu j hj).2.1, (hu j hj).2.2.1,
      le_trans (by linarith) (hu j hj).2.2.2⟩)
    hM (hMk.trans (mul_le_mul_of_nonneg_right hk' h_loc_16021))
  exact ⟨p, hp, σ, h1, lt_of_le_of_lt h_le_515 h2, h3, fun G hG => h4 G (null_of_index_le h_le_515 _ _ _ _ s hG)⟩

theorem place_bound_of_block_size {constantSizeC_1 blockSize_1 : ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1) (hO : block_size_condition blockSize_1) :
    field_valued_point_place_bound_condition := by
  intro d ι κ _ _ n s k hn hk
  obtain ⟨m, hm⟩ : ∃ m, m = max k (max (Fintype.card ι) (max (Fintype.card κ) (max d (max n s)))) := ⟨_, rfl⟩
  have global_bound_of_local_estimates_1 : k ≤ m := by omega
  have h_le_6507 : Fintype.card ι ≤ m := by omega
  have h_le_3811 : Fintype.card κ ≤ m := by omega
  have hdm : d ≤ m := by omega
  have hnm : n ≤ m := by omega
  have eval2_smul_of_is_homogeneous : s ≤ m := by omega
  have hsq : m * m ≤ blockSize_1 m := by rw [← sq]; exact hO.1 m
  have h_le_1884 : m ≤ blockSize_1 m := le_trans (Nat.le_mul_of_pos_left m (by omega)) hsq
  obtain ⟨𝒯, hT, h⟩ := hC (ι × Fin d) (κ × Fin d) Unit n s (blockSize_1 m)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h_le_6507 hdm).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h_le_3811 hdm).trans hsq)
    (by rw [Fintype.card_unit]; omega) hn (hnm.trans h_le_1884) (eval2_smul_of_is_homogeneous.trans h_le_1884)
  obtain ⟨J₀, Q, hH⟩ := exists_uniform_polynomial_trace_realization hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, uniform_parameter_bounds_mono hk global_bound_of_local_estimates_1 (hO.2 d ι κ n s m _ _ h_le_6507 h_le_3811 hdm hn hnm eval2_smul_of_is_homogeneous (h J₀ Q hH))⟩

end w_arith.V.DifferentialHypotheses
