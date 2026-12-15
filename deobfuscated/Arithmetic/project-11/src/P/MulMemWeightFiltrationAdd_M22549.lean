import P.ExistsDenominatorOfPolynomialRelation_M70909

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error.is_adapted_family

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial Finset
open ExplicitBounds_1.IntegralPolynomialModel (polynomial_coordinate_index)

section Degree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
private theorem mem_weight_filtration_mono {Q : Pol_101 K dep} {γ γ' : ℝ} (hQ : Q ∈ weight_filtration_1 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ weight_filtration_1 p dep K ω γ' := by
  rw [weight_filtration_1, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show finrank_adjoin_le_card_of_galois_labels p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem mem_weight_filtration_mul_mono {c m m' : ℕ} {Q : Pol_101 K dep}
    (hQ : Q ∈ weight_filtration_1 p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ weight_filtration_1 p dep K ω ((m' * c : ℕ) : ℝ) :=
  mem_weight_filtration_mono hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem mul_mem_weight_filtration_add {c m m' : ℕ} {Q R : Pol_101 K dep}
    (hQ : Q ∈ weight_filtration_1 p dep K ω ((m * c : ℕ) : ℝ)) (hR : R ∈ weight_filtration_1 p dep K ω ((m' * c : ℕ) : ℝ)) :
    Q * R ∈ weight_filtration_1 p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  mem_weight_filtration_mono (mul_mem_weight_filtration_add_2 hQ hR) (le_of_eq (by push_cast; ring))

theorem pow_mem_weight_filtration {c m : ℕ} {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K ω ((m * c : ℕ) : ℝ))
    (N : ℕ) : Q ^ N ∈ weight_filtration_1 p dep K ω ((N * m * c : ℕ) : ℝ) :=
  mem_weight_filtration_mono (pow_mem_weight_filtration_4 hQ N) (le_of_eq (by push_cast; ring))

theorem prod_mem_weight_filtration {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → Pol_101 K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weight_filtration_1 p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ weight_filtration_1 p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mul_mem_weight_filtration_add (hf i (mem_insert_self i s))
      (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Degree

theorem pullback_blowup_step (d a c : ℕ) (G : Fin d → ℕ) : ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type)
    [Field K] (n : ℕ) (I : Submodule K (polynomial_coordinate_index K n ι)) (g : polynomial_coordinate_index K n ι)
    (h ℓ t w v : Fin d → polynomial_coordinate_index K n ι),
    g ∈ weight_filtration_1 p _ K 1 c →
    (∀ i, h i ∈ weight_filtration_1 p _ K 1 c ∧ ℓ i ∈ weight_filtration_1 p _ K 1 c ∧ t i ∈ weight_filtration_1 p _ K 1 c ∧ w i ∈ weight_filtration_1 p _ K 1 c ∧
      v i ∈ weight_filtration_1 p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
    let F : ℕ → polynomial_coordinate_index K n ι := fun j => g * ∏ i : Fin d,
      if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
    ∀ j : Fin d, F (j + 1) ∈ weight_filtration_1 p _ K 1 k ∧
      F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) *
        weight_filtration_1 p _ K 1 k := by
  set S := ∑ i : Fin d, (a + G i + d * G i)
  refine ⟨(1 + 4 * S) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg szp_100 F j
  have hc : ∀ y : polynomial_coordinate_index K n ι, y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  replace hg := hc _ hg
  choose hh hℓ ht hw wed_100 hI using szp_100
  replace hh := fun i => hc _ (hh i)
  replace hℓ := fun i => hc _ (hℓ i)
  replace ht := fun i => hc _ (ht i)
  replace hw := fun i => hc _ (hw i)
  replace wed_100 := fun i => hc _ (wed_100 i)
  set B : ℕ → Fin d → polynomial_coordinate_index K n ι := fun j' i =>
    if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a with hB
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun _ => rfl
  have h_loc_13235 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i =>
    (sum_le_sum_of_subset (erase_subset _ _)).trans (by simp)
  have h_loc_281 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      weight_filtration_1 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    prod_mem_weight_filtration _ _ _ fun i' _ => pow_mem_weight_filtration (hw i') (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    simp only [hB]
    split_ifs
    · exact mem_weight_filtration_mul_mono (mul_mem_weight_filtration_add (pow_mem_weight_filtration (hℓ i) (a + G i)) (h_loc_281 i))
        (by have := h_loc_13235 i; omega)
    · exact mem_weight_filtration_mul_mono (pow_mem_weight_filtration (hh i) a) (by omega)
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i =>
    single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have bra_100 : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := sum_le_sum_of_subset (erase_subset _ _)
  refine ⟨mem_weight_filtration_mul_mono (mul_mem_weight_filtration_add hg (prod_mem_weight_filtration univ _ _ fun i _ => hfac _ i))
    (by omega), ?_⟩
  set N := a + G j
  set W := ∏ i' ∈ univ.erase j, w i' ^ G j
  set R := g * ∏ i ∈ univ.erase j, B j i with hR
  set x := t j * h j + w j * v j with hx
  have h_exists_12 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := fun i hi => by
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    simp only [hB, show (i : ℕ) < j + 1 ↔ (i : ℕ) < j by omega]
  have h_le_4490 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR]; simp [hB]; ring
  have h_loc_18682 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR, prod_congr rfl h_exists_12]; simp [hB]; ring
  have h_loc_12037 : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have h_mem_1190 : R ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    mem_weight_filtration_mul_mono (mul_mem_weight_filtration_add hg (prod_mem_weight_filtration _ _ _ fun i _ => hfac j i)) (by omega)
  have h_loc_23711 : W ∈ weight_filtration_1 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) :=
    mem_weight_filtration_mul_mono (h_loc_281 j) (by have := h_loc_13235 j; have := he j; omega)
  have h_loc_3150 := mul_mem_weight_filtration_add (ht j) (hh j)
  have hwv := mul_mem_weight_filtration_add (hw j) (wed_100 j)
  have hxm : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := Submodule.add_mem _ h_loc_3150 hwv
  have h_le_7064 : N ≤ S := by have := he j; omega
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have h_loc_15221 : (∏ i, w i) ^ G j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h_loc_20356 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hI j))
  have h_mem_1883 : R * h j ^ a ∈ T := h_le_4490 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [h_loc_18682]; linear_combination (-(R * W)) * geom_sum₂_mul (ℓ j) x N
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul h_loc_20356 ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        weight_filtration_1 p (fun _ : ι => n) K 1 ((2 * N * c : ℕ) : ℝ) :=
      Submodule.sum_mem _ fun i hi => mem_weight_filtration_mul_mono
        (mul_mem_weight_filtration_add (pow_mem_weight_filtration (hℓ j) i) (pow_mem_weight_filtration hxm _))
        (by have := mem_range.1 hi; omega)
    exact mem_weight_filtration_mul_mono (mul_mem_weight_filtration_add (mul_mem_weight_filtration_add h_mem_1190 h_loc_23711) hsum) (by omega)
  rw [hx, add_pow, mul_sum (range (N + 1))]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [mul_comm _ ((N.choose m : ℕ) : polynomial_coordinate_index K n ι), ← mul_assoc, mul_comm (R * W), mul_assoc,
    ← nsmul_eq_mul]
  refine nsmul_mem ?_ _
  by_cases ham : a ≤ m
  · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
    rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
      R * h j ^ a * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
    exact Submodule.mul_mem_mul h_mem_1883 <| mem_weight_filtration_mul_mono
      (mul_mem_weight_filtration_add (mul_mem_weight_filtration_add (mul_mem_weight_filtration_add h_loc_23711 (pow_mem_weight_filtration (ht j) _))
        (pow_mem_weight_filtration (hh j) r)) (pow_mem_weight_filtration hwv _)) (by omega)
  · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
    rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
      w j ^ G j * W * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← h_loc_12037]
    exact Submodule.mul_mem_mul h_loc_15221 <| mem_weight_filtration_mul_mono
      (mul_mem_weight_filtration_add (mul_mem_weight_filtration_add (mul_mem_weight_filtration_add h_mem_1190 (pow_mem_weight_filtration h_loc_3150 m))
        (pow_mem_weight_filtration (hw j) s)) (pow_mem_weight_filtration (wed_100 j) _)) (by omega)

end ExplicitBounds_1.height_bound_with_error.is_adapted_family
