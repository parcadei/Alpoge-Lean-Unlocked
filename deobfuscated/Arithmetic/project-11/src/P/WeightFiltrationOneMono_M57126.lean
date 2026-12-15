import P.MemIffSupportWeightLe_M28137
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem weight_filtration_one_mono {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p dep K 1 γ ≤ weight_filtration_1 p dep K 1 γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem const_mem_unit_weight_filtration {γ : ℝ} (hγ : 0 ≤ γ) (k : K) : (C k : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 γ := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simpa [finrank_adjoin_le_card_of_galois_labels] using hγ

private theorem prod_mem_unit_weight_filtration {α : Type} (s : Finset α) (f : α → Pol_101 K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_filtration_1 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ weight_filtration_1 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using const_mem_unit_weight_filtration p le_rfl (1 : K)
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weight_filtration_add_2 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem
        hi))

private theorem mul_mem_filtered_ideal (J : Submodule K (Pol_101 K dep)) {D e D' : ℝ} (hle : D + e ≤ D') {z
    y : Pol_101 K dep}
    (hz : z ∈ weight_filtration_1 p dep K 1 e) (hy : y ∈ J * weight_filtration_1 p dep K 1 D) : z * y ∈ J * weight_filtration_1 p dep K 1 D' := by
  have blo_104 : J * weight_filtration_1 p dep K 1 D ≤ (J * weight_filtration_1 p dep K 1 D').comap (LinearMap.mulLeft K z) := by
    refine Submodule.mul_le.2 fun j hj q hq => Submodule.mem_comap.2 ?_
    rw [LinearMap.mulLeft_apply, mul_left_comm, mul_comm z q]
    exact Submodule.mul_mem_mul hj (weight_filtration_one_mono p hle (mul_mem_weight_filtration_add_2 hq hz))
  exact Submodule.mem_comap.1 (blo_104 hy)

theorem weight_filtration_combination {τ : Type} [Fintype τ] [DecidableEq τ] (J : Submodule K (Pol_101 K
    dep))
    (v A : τ → Pol_101 K dep) (G : τ → ℕ) (T : ℕ) (c : K) (hc : c ≠ 0) (wed_100 : ∀ g, v g ∈ weight_filtration_1 p dep K 1 1)
    (hA : ∀ g, A g ∈ weight_filtration_1 p dep K 1 1)
    (hrel : (∑ g, A g * ∏ g' ∈ Finset.univ.erase g, v g' ^ G g') - C c ∈ J) {P : Pol_101 K dep} {D : ℝ}
    (hP0 : P ∈ weight_filtration_1 p dep K 1 D)
    (hP : ∀ g, P ∈ Submodule.span K {v g ^ (G g * T)} * weight_filtration_1 p dep K 1 D ⊔ J * weight_filtration_1 p dep K 1 D) :
    P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * weight_filtration_1 p dep K 1 (D + Fintype.card τ * T * (1 + ∑
        g, G g)) ⊔
      J * weight_filtration_1 p dep K 1 (D + Fintype.card τ * T * (1 + ∑ g, G g)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + ∑ g, (G g : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card τ * T := ⟨_, rfl⟩
  have coefficient_norm_4 : 1 ≤ L := by
    have : (0 : ℝ) ≤ ∑ g, (G g : ℝ) := Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
    rw [hL]; linarith
  have he : D + (n : ℝ) * L = D + Fintype.card τ * T * (1 + ∑ g, G g) := by
    rw [hn, hL]; push_cast; ring
  rw [← he]
  obtain ⟨e, lie_bracket_eq_zero_of_ne⟩ : ∃ e : ℝ, e = D + (n : ℝ) * L := ⟨_, rfl⟩
  rw [← lie_bracket_eq_zero_of_ne]
  have h_loc_18705 : D ≤ e := by
    have : (0 : ℝ) ≤ n * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [lie_bracket_eq_zero_of_ne]; linarith
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · have h_loc_4856 : C c ∈ J := by simpa using hrel
    have hPc : C c * (c⁻¹ • P)    = P := by
      rw [mul_smul_comm, C_mul',  smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine Submodule.mem_sup_right ?_
    rw [← hPc]
    exact Submodule.mul_mem_mul   h_loc_4856 (weight_filtration_one_mono p h_loc_18705 (Submodule.smul_mem _ _ hP0))
  obtain ⟨W, h_loc_14994⟩ : ∃ W : τ → Pol_101 K dep, W = fun g => ∏ g' ∈ Finset.univ.erase g, v g' ^ G g' :=
      ⟨_, rfl⟩
  obtain ⟨S, h_loc_17124⟩ : ∃ S : Pol_101 K dep, S = ∑ g, A g * W g := ⟨_, rfl⟩
  have h_mem_795 : S - C c ∈ J := by rw [h_loc_17124, h_loc_14994]; exact hrel
  have h_loc_3366 : ∀ g, W g * v g ^ G g = ∏ g', v g' ^ G g' := by
    intro g; rw [h_loc_14994]; exact Finset.prod_erase_mul _ _ (Finset.mem_univ g)
  have hW : ∀ g, W g ∈ weight_filtration_1 p dep K 1 (L - 1) := by
    intro g
    rw [h_loc_14994]
    refine weight_filtration_one_mono p ?_ (prod_mem_unit_weight_filtration p (Finset.univ.erase g) (fun g' => v g' ^ G g')
      (fun g' => (G g' : ℝ) * 1) fun g' _ => pow_mem_weight_filtration_4 (wed_100 g') (G g'))
    simp only [mul_one]
    rw [hL, add_sub_cancel_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
  have h_le_4083 : ∀ g, A g * W g ∈ weight_filtration_1 p dep K 1 L := by
    intro g
    have h := mul_mem_weight_filtration_add_2 (hA g) (hW g)
    rwa [show (1 : ℝ) + (L - 1) = L by ring] at h
  have hS : S ∈ weight_filtration_1 p dep K 1 L := by rw [h_loc_17124]; exact sum_mem fun g _ => h_le_4083 g
  obtain ⟨R, h_loc_18331⟩ : ∃ R : Pol_101 K dep, R = ∑ i ∈ Finset.range n, S ^ i * C c ^ (n - 1 - i) := ⟨_, rfl⟩
  have h_loc_24468 : R * (S - C c) = S ^ n - C c ^ n := by rw [h_loc_18331]; exact geom_sum₂_mul S (C c) n
  have hR : R ∈ weight_filtration_1 p dep K 1 (n * L) := by
    rw [h_loc_18331]
    refine sum_mem fun i hi => ?_
    have h1 := mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hS i) (const_mem_unit_weight_filtration p (dep := dep) le_rfl (c ^ (n - 1 - i)))
    rw [add_zero, map_pow] at h1
    refine weight_filtration_one_mono p ?_ h1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hi).le) (by linarith)
  have blo_104 : (S ^ n - C c ^ n) * P ∈ J * weight_filtration_1 p dep K 1 e := by
    rw [← h_loc_24468, show R * (S - C c) * P = (S - C c) * (R * P) by ring]
    exact Submodule.mul_mem_mul h_mem_795 (weight_filtration_one_mono p (by rw [lie_bracket_eq_zero_of_ne]; linarith) (mul_mem_weight_filtration_add_2 hR hP0))
  have hSn : S ^ n * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * weight_filtration_1 p dep K 1 e ⊔ J * weight_filtration_1 p dep
      K 1 e := by
    rw [h_loc_17124, Finset.sum_pow', Finset.sum_mul]
    refine sum_mem fun φ _ => ?_
    obtain ⟨g, hg⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := φ) (n := T)
      (by rw [Fintype.card_fin, hn])
    obtain ⟨F, h_loc_4425, h_loc_4166⟩ := Finset.exists_subset_card_eq hg
    have hFg : ∀ i ∈ F, φ i = g := fun i hi => (Finset.mem_filter.1 (h_loc_4425 hi)).2
    have h_loc_699 : ∏ i ∈ F, A (φ i) * W (φ i) = (A g * W g) ^ T := by
      rw [← h_loc_4166, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [hFg i hi]
    have hcard : (T : ℝ) + (Fᶜ.card : ℝ) = n := by
      have h := Finset.card_add_card_compl F
      rw [h_loc_4166, Fintype.card_fin] at h
      exact_mod_cast h
    have four_mul_sq_le_size : (n : ℝ) * L = T * L + Fᶜ.card * L := by rw [← hcard]; ring
    have h_mem_1944 : (T : ℝ) * 1 ≤ T * L := mul_le_mul_of_nonneg_left coefficient_norm_4 (Nat.cast_nonneg T)
    have hQ := prod_mem_unit_weight_filtration p Fᶜ (fun i => A (φ i) * W (φ i)) (fun _ => L) fun i _ => h_le_4083 (φ i)
    rw [Finset.sum_const, nsmul_eq_mul] at hQ
    rw [← Finset.prod_mul_prod_compl F, h_loc_699]
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hP g)
    obtain ⟨q, hq, h_loc_6467⟩ := Submodule.mem_span_singleton_mul.1 hx
    rw [← hxy, ← h_loc_6467, mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [show (A g * W g) ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * (v g ^ (G g * T) * q) =
          (W g * v g ^ G g) ^ T * (A g ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * q) by
              rw [pow_mul]; ring, h_loc_3366 g]
      refine Submodule.mem_span_singleton_mul.2 ⟨_, weight_filtration_one_mono p ?_ (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4
          (hA g) T) hQ) hq), rfl⟩
      rw [lie_bracket_eq_zero_of_ne]; linarith
    · exact mul_mem_filtered_ideal p J (by rw [lie_bracket_eq_zero_of_ne]; linarith) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h_le_4083 g) T) hQ) hy
  have uniform_point_valuation_bound : C (c ^ n) * P = S ^ n * P - (S ^ n - C c ^ n) * P := by rw [map_pow]; ring
  have hmem : C (c ^ n) * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * weight_filtration_1 p dep K 1 e ⊔ J * weight_filtration_1
      p dep K 1 e := by
    rw [uniform_point_valuation_bound]; exact sub_mem hSn (Submodule.mem_sup_right blo_104)
  have hPc : (c ^ n)⁻¹ • (C (c ^ n) * P) = P := by
    rw [C_mul', smul_smul, inv_mul_cancel₀ (pow_ne_zero n hc), one_smul]
  rw [← hPc]
  exact Submodule.smul_mem _ _ hmem
end

end ExplicitBounds_1.EffectiveSubspace_1
