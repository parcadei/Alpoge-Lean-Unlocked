import P.ReductionAndAtlasHypotheses_M18148

noncomputable section

open MvPolynomial Filter SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.UltrametricEstimates

section nonarchimedean_sum_le_one_mul
variable {F : Type} [Field F] {v : AbsoluteValue F ℝ} (h : IsNonarchimedean v)
include h

theorem nonarchimedean_sum_le {α : Type} (s : Finset α) (f : α → F) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, v (f i) ≤ C) :
    v (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction f (fun y => v y ≤ C) (fun a b ha hb => (h a b).trans (max_le ha hb)) (by simpa using hC) hf

theorem valuation_nat_cast_le_one_9 (n : ℕ) : v n ≤ 1 := by
  simpa using nonarchimedean_sum_le h (Finset.range n) (fun _ => (1 : F)) zero_le_one fun _ _ => by simp

theorem valuation_le_of_dvd {a b : ℕ} (e : a ∣ b) : v b ≤ v a := by
  obtain ⟨c, rfl⟩ := e
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (valuation_nat_cast_le_one_9 h c)

theorem valuation_den_mul_rat_le_one [CharZero F] (c : ℚ) : v c.den * v c ≤ 1 := by
  have : (c.den : F) * c = c.num := by exact_mod_cast Rat.den_mul_eq_num c
  rw [← map_mul, this]
  obtain ⟨n, e | e⟩ := c.num.eq_nat_or_neg <;> rw [e] <;> simpa using valuation_nat_cast_le_one_9 h n

end nonarchimedean_sum_le_one_mul

theorem exists_ring_model_of_galois_rat_func (hz : valuation_subring_finite_subcover) (hp : MarkedSubalgebraFamily) {K J : Type} [Field K] [CharZero K] (T : J → Finset K) (S : Finset K)
    (h : ∀ O : ValuationSubring K, Over ℚ O → (S : Set K) ⊆ O → ∃ j, (T j : Set K) ⊆ O) :
    ∃ (s : Finset J) (M : ℕ) (H : Finset K), 0 < M ∧ ∀ (B : Subalgebra ℚ K) (F : Type) [Field F] [CharZero F]
      (φ : B →+* F) (ev : K → F) (v : AbsoluteValue F ℝ), (∀ u : B, ev u = φ u) → (∀ y ∈ H, y ∈ B) →
      (∀ y ∈ S, v (ev y) ≤ 1) → ((∀ c : ℚ, v c = |(c : ℝ)|) → ∃ j ∈ s, ∀ y ∈ T j, y ∈ B → v (ev y) ≤ M) ∧
        (IsNonarchimedean v → ∃ j ∈ s, ∀ y ∈ T j, y ∈ B → v M * v (ev y) ≤ 1) := by
  obtain ⟨s, hs⟩ := hz K J (Set.range (algebraMap ℚ K) ∪ S) (fun j => T j) (fun j => (T j).finite_toSet) fun O hO =>
    h O (fun a => hO (.inl ⟨a, rfl⟩)) fun y hy => hO (.inr hy)
  obtain ⟨c, e, H, hH⟩ := hp ℚ K s S (fun j => T j) fun O o hO => by
    obtain ⟨j, hj, q⟩ := hs O (Set.union_subset (Set.range_subset_iff.2 o) hO)
    exact ⟨⟨j, hj⟩, q⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ y ∈ c, |(y : ℝ)|)
  have d0 : 0 < ∏ y ∈ c, y.den := Finset.prod_pos fun y _ => y.pos
  have exists_monic_division_degree_bound : ∀ y ∈ c, y.den ∣ ∏ y ∈ c, y.den := fun y hy => Finset.dvd_prod_of_mem _ hy
  generalize ∏ y ∈ c, y.den = d at d0 exists_monic_division_degree_bound
  refine ⟨s, (e + 1) * (n + 1) ^ e * d ^ e, H, by positivity, fun B F _ _ φ ev v exi_115 hB hS => ?_⟩
  have rc : ∀ y : ℚ, φ (algebraMap ℚ B y) = y := fun y => eq_ratCast (φ.comp (algebraMap ℚ B)) y
  have hS' : ∀ R : ℝ, 1 ≤ R → ∀ y : B, (y : K) ∈ S → v (φ y) ≤ R := fun R hR y hy => by
    rw [← exi_115]; exact (hS _ hy).trans hR
  refine ⟨fun ha => ?_, fun nonarchimedean_sum_le_one_mul => ?_⟩
  · have r1 : (1 : ℝ) ≤ n + 1 := le_add_of_nonneg_left n.cast_nonneg
    obtain ⟨j, hj⟩ := (hH B F φ v (n + 1) hB r1 (fun y hy => by
      rw [rc, ha]
      exact ((Finset.single_le_sum (f := fun y : ℚ => |(y : ℝ)|) (fun _ _ => abs_nonneg _) hy).trans hn).trans
        (le_add_of_nonneg_right zero_le_one)) (hS' _ r1)).1
    refine ⟨j, j.2, fun y hy b => ((congrArg v (exi_115 ⟨y, b⟩)).trans_le (hj ⟨y, b⟩ hy)).trans ?_⟩
    have : e * (n + 1) ^ e ≤ (e + 1) * (n + 1) ^ e * d ^ e :=
      (Nat.mul_le_mul_right _ e.le_succ).trans (Nat.le_mul_of_pos_right _ (pow_pos d0 e))
    exact_mod_cast this
  · have v0 : 0 < v d := v.pos (Nat.cast_ne_zero.2 d0.ne')
    have r1 : (1 : ℝ) ≤ (v d)⁻¹ := (one_le_inv₀ v0).2 (valuation_nat_cast_le_one_9 nonarchimedean_sum_le_one_mul d)
    obtain ⟨j, hj⟩ := (hH B F φ v (v d)⁻¹ hB r1 (fun y hy => by
      rw [rc, inv_eq_one_div, le_div_iff₀' v0]
      exact (mul_le_mul_of_nonneg_right (valuation_le_of_dvd nonarchimedean_sum_le_one_mul (exists_monic_division_degree_bound y hy)) (v.nonneg _)).trans (valuation_den_mul_rat_le_one nonarchimedean_sum_le_one_mul y)) (hS' _ r1)).2 nonarchimedean_sum_le_one_mul
    refine ⟨j, j.2, fun y hy b => (mul_le_mul (valuation_le_of_dvd nonarchimedean_sum_le_one_mul (Dvd.intro_left _ rfl))
      ((congrArg v (exi_115 ⟨y, b⟩)).trans_le (hj ⟨y, b⟩ hy)) (v.nonneg _) (v.nonneg _)).trans_eq ?_⟩
    rw [Nat.cast_pow, map_pow, ← mul_pow, mul_inv_cancel₀ v0.ne', one_pow]

theorem bilinear_column_expansion {F : Type} [CommRing F] {m p q : ℕ} (π : (Fin m → Fin p) → F) (t : Fin p → Fin q → F)
    (L : Fin m → Fin q → F) : sum_bilinear_columns_mul_transpose π (fun i b => ∑ l, t b l * L i l) =
      ∑ I : Fin m → Fin q, (∏ i, L i (I i)) * sum_bilinear_columns_mul_transpose π fun i b => t b (I i) := by
  simp only [sum_bilinear_columns_mul_transpose, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {K : Type} [Field K] [CharZero K]

theorem aeval_mem_of_rat_mem {σ ι : Type} [SetLike σ K] [SubringClass σ K] (S : σ) (h0 : ∀ a : ℚ, algebraMap ℚ K a ∈ S) {x : ι → K}
    (hx : ∀ i, x i ∈ S) (P : MvPolynomial ι ℚ) : aeval x P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact h0 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

structure DifferentialGeneratingSystem {p : ℕ} (τ : Fin p → K) where
  q : ℕ
  z : Fin q → K
  t : Fin p → Fin q → K
  nz : ∀ i, z i ≠ 0
  aev_100 : ∀ (D : Derivation ℚ K K) (a : Fin p), D (τ a) = ∑ i, t a i * (D (z i) / z i)

def DifferentialGeneratingSystem.g {p m : ℕ} {τ : Fin p → K} (f : DifferentialGeneratingSystem τ) (π : (Fin m → Fin p) → K) (w : Fin (p + 1) × (Fin m → Fin f.q)) : K :=
  tendsto_of_flat_valuation_transfer τ w.1 * sum_bilinear_columns_mul_transpose π fun s a => f.t a (w.2 s)

section ev
variable {B : Subalgebra ℚ K} {F : Type} [Field F] {φ : B →+* F} {ev : K → F} (exi_115 : ∀ u : B, ev u = φ u)
include exi_115

theorem ev_mul_congr {a b : K} (ha : a ∈ B) (hb : b ∈ B) : ev (a * b) = ev a * ev b :=
  (exi_115 (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul φ _ _).trans (by rw [← exi_115, ← exi_115]))

theorem ev_add {a b : K} (ha : a ∈ B) (hb : b ∈ B) : ev (a + b) = ev a + ev b :=
  (exi_115 (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add φ _ _).trans (by rw [← exi_115, ← exi_115]))

theorem eval_inv_mul_eval {a : K} (ha : a ∈ B) (hb : a⁻¹ ∈ B) (a0 : a ≠ 0) : ev a⁻¹ * ev a = 1 := by
  rw [← ev_mul_congr exi_115 hb ha, inv_mul_cancel₀ a0]
  exact (exi_115 1).trans (map_one φ)

theorem polynomial_eval_congr_mod_maximal {α : Type} [Fintype α] {f : α → K} (h : ∀ i, f i ∈ B) : ev (∑ i, f i) = ∑ i, ev (f i) := by
  have e : ((∑ i, (⟨f i, h i⟩ : B) : B) : K) = ∑ i, f i := map_sum B.val (fun i => (⟨f i, h i⟩ : B)) Finset.univ
  rw [← e, exi_115, map_sum]
  exact Finset.sum_congr rfl fun i _ => (exi_115 ⟨f i, h i⟩).symm

theorem coeff_prod_linear_apply {α : Type} [Fintype α] {f : α → K} (h : ∀ i, f i ∈ B) : ev (∏ i, f i) = ∏ i, ev (f i) := by
  have e : ((∏ i, (⟨f i, h i⟩ : B) : B) : K) = ∏ i, f i := map_prod B.val (fun i => (⟨f i, h i⟩ : B)) Finset.univ
  rw [← e, exi_115, map_prod]
  exact Finset.prod_congr rfl fun i _ => (exi_115 ⟨f i, h i⟩).symm

theorem aeval_comp_on_subring [CharZero F] {ι : Type} {x : ι → K} (hx : ∀ i, x i ∈ B) (P : MvPolynomial ι ℚ) :
    aeval (ev ∘ x) P = ev (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ((exi_115 (algebraMap ℚ B a)).trans (eq_ratCast (φ.comp (algebraMap ℚ B)) a)).symm
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ev_add exi_115 (aeval_mem_of_rat_mem B B.algebraMap_mem hx p) (aeval_mem_of_rat_mem B B.algebraMap_mem hx q)]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, aeval_X, aeval_X, ev_mul_congr exi_115 (aeval_mem_of_rat_mem B B.algebraMap_mem hx p) (hx i)]; rfl

theorem exists_dual_tangent_expansion {p m : ℕ} {τ : Fin p → K} (f : DifferentialGeneratingSystem τ) (π : (Fin m → Fin p) → K) {σ : Type} [Fintype σ]
    (δ : σ → Derivation ℚ K K) (t : Fin m → σ → F) (a : Fin (p + 1)) (h1 : tendsto_of_flat_valuation_transfer τ a ∈ B) (hπ : ∀ I, π I ∈ B)
    (ht : ∀ b l, f.t b l ∈ B) (hz : ∀ l, f.z l ∈ B ∧ (f.z l)⁻¹ ∈ B ∧ ∀ c, δ c (f.z l) ∈ B) :
    (∀ I, f.g π (a, I) ∈ B) ∧ ev (tendsto_of_flat_valuation_transfer τ a) * sum_bilinear_columns_mul_transpose (ev ∘ π) (fun i b => ∑ c, t i c * ev (δ c (τ b))) =
      ∑ I : Fin m → Fin f.q, (∏ i, (∑ c, t i c * ev (δ c (f.z (I i)))) / ev (f.z (I i))) * ev (f.g π (a, I)) := by
  have m1 : ∀ (I : Fin m → Fin f.q) (J : Fin m → Fin p), π J * ∏ i, f.t (J i) (I i) ∈ B := fun I J =>
    mul_mem (hπ J) (prod_mem fun i _ => ht _ _)
  have dot_product_singleton_words : ∀ I : Fin m → Fin f.q, (sum_bilinear_columns_mul_transpose π fun s b => f.t b (I s)) ∈ B := fun I => sum_mem fun J _ => m1 I J
  refine ⟨fun I => mul_mem h1 (dot_product_singleton_words I), ?_⟩
  have e0 : ∀ b c, ev (δ c (τ b)) = ∑ l, ev (f.t b l) * (ev (δ c (f.z l)) * (ev (f.z l))⁻¹) := fun b c => by
    simp only [f.aev_100, div_eq_mul_inv]
    rw [polynomial_eval_congr_mod_maximal exi_115 fun l => mul_mem (ht b l) (mul_mem ((hz l).2.2 c) (hz l).2.1)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ev_mul_congr exi_115 (ht b l) (mul_mem ((hz l).2.2 c) (hz l).2.1), ev_mul_congr exi_115 ((hz l).2.2 c) (hz l).2.1,
      eq_inv_of_mul_eq_one_left (eval_inv_mul_eval exi_115 (hz l).1 (hz l).2.1 (f.nz l))]
  have e1 : ∀ i b, ∑ c, t i c * ev (δ c (τ b)) =
      ∑ l, ev (f.t b l) * ((∑ c, t i c * ev (δ c (f.z l))) / ev (f.z l)) := fun i b => by
    simp only [e0, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ I, ev (f.g π (a, I)) = ev (tendsto_of_flat_valuation_transfer τ a) * sum_bilinear_columns_mul_transpose (ev ∘ π) fun s b => ev (f.t b (I s)) := fun I => by
    refine (ev_mul_congr exi_115 h1 (dot_product_singleton_words I)).trans (congrArg _ ((polynomial_eval_congr_mod_maximal exi_115 (m1 I)).trans (Finset.sum_congr rfl fun J _ => ?_)))
    rw [ev_mul_congr exi_115 (hπ J) (prod_mem fun i _ => ht _ _), coeff_prod_linear_apply exi_115 fun i => ht _ _]; rfl
  simp only [e1, e2]
  rw [bilinear_column_expansion (ev ∘ π) (fun b l => ev (f.t b l)) fun i l => (∑ c, t i c * ev (δ c (f.z l))) / ev (f.z l), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ev

theorem valuation_product_of_root_comparison {F : Type} [Field F] (v : AbsoluteValue F ℝ) {m : ℕ} (y : Fin m → F) {Λ : ℝ} (h : ∀ i, v (y i) ≤ Λ) :
    v (∏ i, y i) ≤ Λ ^ m := by
  rw [map_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => v.nonneg (y i)) fun i _ => h i

end ProjectiveVarieties_1.UltrametricEstimates

namespace ProjectiveVarieties_1
open UltrametricEstimates

theorem absolute_value_bound_of_marked_family : ReductionAndAtlasHypotheses → MarkedSubalgebraFamily → polynomial_transfer_valuation_bounds := by
  intro o hp K ι _ _ _ s p m x ψ τ π _ _ _ hF σ _ δ
  classical
  let T₀ : DifferentialGeneratingSystem τ → Finset K := fun f => Finset.univ.image (f.g π)
  let T₁ : DifferentialGeneratingSystem τ → Finset K := fun f => T₀ f ∪ Finset.univ.image f.z ∪ Finset.univ.image fun l => (f.z l)⁻¹
  obtain ⟨s₀, M₀, H₀, M0, c₀⟩ := exists_ring_model_of_galois_rat_func o.hypersurface_valuation_condition_4 hp T₀ ∅ fun O hO _ => by
    obtain ⟨q, z, t, a, b, c⟩ := hF O hO
    refine ⟨⟨q, z, t, fun i => (a i).1, b⟩, fun y hy => ?_⟩
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact c w.1 w.2
  choose s₁ M₁ H₁ FreeGradedGenerators c₁ using fun l : {l // aeval x (ψ l) ≠ 0} =>
    exists_ring_model_of_galois_rat_func o.hypersurface_valuation_condition_4 hp T₁ (insert (aeval x (ψ l))⁻¹ (Finset.univ.image x)) fun O hO hS => by
      obtain ⟨q, z, t, a, b, c⟩ := hF O hO
      have hx : ∀ i, x i ∈ O := fun i => hS (by simp)
      have ist_101 := (O.valuation_le_one_iff _).2 (hS (Finset.mem_insert_self _ _))
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 l.2))] at ist_101
      have u := fun i => (a i).2 ⟨hx, l, le_antisymm ((O.valuation_le_one_iff _).2 (aeval_mem_of_rat_mem O hO hx _)) ist_101⟩
      refine ⟨⟨q, z, t, fun i => (a i).1, b⟩, fun y hy => ?_⟩
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy <;> obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
        · exact c w.1 w.2
        · exact (O.valuation_le_one_iff _).1 (u w).le
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
        exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, u w, inv_one])
  let S := s₀ ∪ Finset.univ.biUnion s₁
  let Z := S.biUnion fun f => Finset.univ.image f.z
  have e1 : ∀ y, ∀ᶠ T : Finset K in atTop, y ∈ T := fun y =>
    (eventually_ge_atTop {y}).mono fun T h => Finset.singleton_subset_iff.1 h
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization⟩ : ∃ T : Finset K, (∀ y ∈ H₀, y ∈ T) ∧ (∀ l, ∀ y ∈ H₁ l, y ∈ T) ∧ (∀ i, x i ∈ T) ∧
      (∀ l, (aeval x (ψ l))⁻¹ ∈ T) ∧ (∀ a, tendsto_of_flat_valuation_transfer τ a ∈ T) ∧ (∀ I, π I ∈ T) ∧ ∀ f ∈ S, (∀ b l, f.t b l ∈ T) ∧
        ∀ l, f.z l ∈ T ∧ (f.z l)⁻¹ ∈ T ∧ ∀ c, δ c (f.z l) ∈ T := by
    refine Eventually.exists (f := atTop) ?_
    simp only [eventually_and, eventually_all, eventually_all_finset, e1, implies_true, and_self]
  have P0 : 0 < ∏ l, M₁ l := Finset.prod_pos fun l _ => FreeGradedGenerators l
  refine ⟨Z.card, (∑ f ∈ s₀, f.q + 1) ^ m * M₀ * ∏ l, M₁ l, fun l => Z.equivFin.symm l, T, by positivity, fun l => ?_,
    fun B F _ _ φ ev v t a hT exi_115 => ?_⟩
  · obtain ⟨f, -, hf⟩ := Finset.mem_biUnion.1 (Z.equivFin.symm l).2
    obtain ⟨w, -, e⟩ := Finset.mem_image.1 hf
    exact fun h => f.nz w (e.trans h)
  intro val eta_100
  have homogeneous_frobenius_lift : ∀ f ∈ S, ∀ l, ∃ l', (Z.equivFin.symm l' : K) = f.z l := fun f hf l =>
    ⟨Z.equivFin ⟨f.z l, Finset.mem_biUnion.2 ⟨f, hf, by simp⟩⟩, by simp⟩
  have ex := fun f (hf : f ∈ S) => exists_dual_tangent_expansion exi_115 f π δ t a (hT (valuation_of_lie_reduction_1 a)) (fun I => hT (polynomial_criterion_of_valuation_reduction I)) (fun b l => hT ((prime_condition_of_torsion_uniformization f hf).1 b l))
    fun l => ⟨hT ((prime_condition_of_torsion_uniformization f hf).2 l).1, hT ((prime_condition_of_torsion_uniformization f hf).2 l).2.1, fun c => hT (((prime_condition_of_torsion_uniformization f hf).2 l).2.2 c)⟩
  have symmetric_shear_conjugation : ∀ f I, f.g π (a, I) ∈ T₀ f := fun f I => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨fun Λ hΛ hl => ?_, fun nonarchimedean_sum_le_one_mul v1 hx ⟨l, hl⟩ hz => ?_⟩
  · obtain ⟨ar, galois_valuation_estimate⟩ := c₀ B F φ ev v exi_115 (fun y hy => hT (t1 y hy)) (by simp)
    have pr : ∀ f ∈ S, ∀ I : Fin m → Fin f.q,
        v (∏ i, (∑ c, t i c * ev (δ c (f.z (I i)))) / ev (f.z (I i))) ≤ Λ ^ m := fun f hf I => valuation_product_of_root_comparison v _ fun i => by
      obtain ⟨l', e⟩ := homogeneous_frobenius_lift f hf (I i)
      rw [← e]; exact hl i l'
    have h_loc_11639 : 0 ≤ Λ ^ m := pow_nonneg (zero_le_one.trans hΛ) m
    refine ⟨fun ha => ?_, fun nonarchimedean_sum_le_one_mul => ?_⟩
    · obtain ⟨f, hf, b⟩ := ar ha
      have hf' : f ∈ S := Finset.mem_union_left _ hf
      refine (congrArg v (ex f hf').2).trans_le ((v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Λ ^ m * M₀) fun I _ => ?_).trans ?_))
      · rw [map_mul]
        exact mul_le_mul (pr f hf' I) (b _ (symmetric_shear_conjugation f I) ((ex f hf').1 I)) (v.nonneg _) h_loc_11639
      · have : f.q ^ m * M₀ ≤ (∑ f ∈ s₀, f.q + 1) ^ m * M₀ * ∏ l, M₁ l := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
          ((Finset.single_le_sum (f := fun f : DifferentialGeneratingSystem τ => f.q) (fun _ _ => Nat.zero_le _) hf).trans (Nat.le_succ _)) m)).trans
          (Nat.le_mul_of_pos_right _ P0)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) h_loc_11639)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    · obtain ⟨f, hf, b⟩ := galois_valuation_estimate nonarchimedean_sum_le_one_mul
      have hf' : f ∈ S := Finset.mem_union_left _ hf
      rw [show val = _ from (ex f hf').2, Finset.mul_sum]
      refine nonarchimedean_sum_le nonarchimedean_sum_le_one_mul _ _ h_loc_11639 fun I _ => ?_
      rw [mul_left_comm, map_mul, map_mul]
      exact (mul_le_mul (pr f hf' I) ((mul_le_mul_of_nonneg_right (valuation_le_of_dvd nonarchimedean_sum_le_one_mul ((Dvd.intro_left _ rfl).mul_right _))
        (v.nonneg _)).trans (b _ (symmetric_shear_conjugation f I) ((ex f hf').1 I))) (mul_nonneg (v.nonneg _) (v.nonneg _)) h_loc_11639).trans_eq (mul_one _)
  · have h_mem_1595 : ∀ i, x i ∈ B := fun i => hT (matrix_submodule_bound_combined i)
    rw [aeval_comp_on_subring exi_115 h_mem_1595] at hl
    have analytic_at_of_local_condition : aeval x (ψ l) ≠ 0 := fun e => by
      rw [e, show ev 0 = 0 from (exi_115 0).trans (map_zero φ), map_zero] at hl
      exact zero_ne_one hl
    obtain ⟨f, hf, b⟩ := (c₁ ⟨l, analytic_at_of_local_condition⟩ B F φ ev v exi_115 (fun y hy => hT (t2 _ y hy)) fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · have := congrArg v (eval_inv_mul_eval exi_115 (aeval_mem_of_rat_mem B B.algebraMap_mem h_mem_1595 (ψ l)) (hT (integral_base_of_positive_level l)) analytic_at_of_local_condition)
        rw [map_mul, hl, mul_one, map_one] at this
        exact this.le
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact hx i).2 nonarchimedean_sum_le_one_mul
    have hf' : f ∈ S := Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hf⟩)
    have m1 : v (M₁ ⟨l, analytic_at_of_local_condition⟩) = 1 := le_antisymm (valuation_nat_cast_le_one_9 nonarchimedean_sum_le_one_mul _)
      (v1.ge.trans (valuation_le_of_dvd nonarchimedean_sum_le_one_mul ((Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).mul_left _)))
    simp only [m1, one_mul] at b
    rw [show val = _ from (ex f hf').2]
    refine nonarchimedean_sum_le nonarchimedean_sum_le_one_mul _ _ zero_le_one fun I _ => ?_
    rw [map_mul]
    refine mul_le_one₀ ((valuation_product_of_root_comparison v _ fun i => ?_).trans_eq (one_pow m)) (v.nonneg _)
      (b _ (Finset.mem_union_left _ (Finset.mem_union_left _ (symmetric_shear_conjugation f I))) ((ex f hf').1 I))
    obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, -⟩ := (prime_condition_of_torsion_uniformization f hf').2 (I i)
    have evr_100 := b _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (I i))))) (hT map_zeta_ratio_inv_action)
    have blm_100 := b _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (I i)))) (hT determinant_product_equations_of_fintype)
    have def_100 := congrArg v (eval_inv_mul_eval exi_115 (hT map_zeta_ratio_inv_action) (hT determinant_product_equations_of_fintype) (f.nz _))
    rw [map_mul, map_one] at def_100
    have par_102 : v (ev (f.z (I i))) = 1 := le_antisymm evr_100 (def_100.ge.trans (mul_le_of_le_one_left (v.nonneg _) blm_100))
    obtain ⟨l', e⟩ := homogeneous_frobenius_lift f hf' (I i)
    rw [← e] at par_102 ⊢
    exact hz i l' par_102

end ProjectiveVarieties_1
