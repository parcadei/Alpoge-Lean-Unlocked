module
public import P.PolynomialMapOfCoefficients_M83552

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

universe u

structure FiberwiseLinearLifting {Ω : Type u} {B : Type} [CommRing B] {k : Ω → Type} [∀ o, Field (k o)]
    (ev : ∀ o, B →+* k o) : Prop where
  eq_zero : ∀ b : B, (∀ o, ev o b = 0) → b = 0
  solve : ∀ (m n : Type) [Fintype m] [Fintype n] (M : Matrix m n B) (b : m → B),
    (∀ o, ∃ x : n → k o, (M.map (ev o)).mulVec x = fun i => ev o (b i)) → ∃ x : n → B, M.mulVec x = b
  avoid : ∀ (m n : Type) [Fintype m] [Fintype n] (M : Matrix m n B) (c : ℕ) (γ : Ω → Type) [∀ o, Finite (γ o)]
    (l : ∀ o, γ o → Module.Dual (k o) (n → k o)), (∀ o, Nat.card (γ o) ≤ c) →
    (∀ o i, ∃ x : n → k o, (M.map (ev o)).mulVec x = 0 ∧ l o i x ≠ 0) →
    ∃ x : n → B, M.mulVec x = 0 ∧ ∀ o i, l o i (fun j => ev o (x j)) ≠ 0

section Helpers

variable {R S : Type} [CommRing R] [CommRing S]

private theorem map_coeff_coeff (f : R →+* S) (u : R[X][Y]) (i j : ℕ) :
    ((u.map (mapRingHom f)).coeff j).coeff i = f ((u.coeff j).coeff i) := by
  simp only [coeff_map, coe_mapRingHom]

private theorem mod_by_monic_sub_sum_smul {ι : Type} [Fintype ι] (G c : R[X][Y]) (t : ι → R) (v : ι → R[X][Y]) :
    (c - ∑ l, t l • v l) %ₘ G = c %ₘ G - ∑ l, t l • (v l %ₘ G) := by
  have h := (modByMonicHom G).map_sub c (∑ l, t l • v l)
  simp only [map_sum, LinearMap.map_smul_of_tower, modByMonicHom_apply] at h
  exact h

private theorem dvd_sub_sum_iff_remainder_eq {ι : Type} [Fintype ι] {G : R[X][Y]} (hG : G.Monic) (c : R[X][Y])
    (t : ι → R) (v : ι → R[X][Y]) : G ∣ c - ∑ l, t l • v l ↔ c %ₘ G = ∑ l, t l • (v l %ₘ G) := by
  rw [← modByMonic_eq_zero_iff_dvd hG, mod_by_monic_sub_sum_smul, sub_eq_zero]

private theorem dvd_sum_iff_remainder_sum_zero {ι : Type} [Fintype ι] {G : R[X][Y]} (hG : G.Monic) (t : ι → R)
    (v : ι → R[X][Y]) : G ∣ ∑ l, t l • v l ↔ 0 = ∑ l, t l • (v l %ₘ G) := by
  rw [← dvd_neg, ← zero_sub, dvd_sub_sum_iff_remainder_eq hG, zero_modByMonic]

private def modular_vector_condition (D : ℕ) (u : R[X][Y]) : Prop :=
  ∀ i j, (u.coeff j).coeff i ≠ 0 → i < D ∧ j < D

private theorem modular_vector_condition.map {D : ℕ} {u : R[X][Y]} (h : modular_vector_condition D u) (f : R →+* S) :
    modular_vector_condition D (u.map (mapRingHom f)) := by
  intro i j hij
  rw [map_coeff_coeff] at hij
  exact h i j fun h' => hij (by rw [h', map_zero])

private theorem modular_vector_zero (D : ℕ) : modular_vector_condition D (0 : R[X][Y]) :=
  fun _ _ h => (h (by simp)).elim

private theorem exists_uniform_modular_bound_1 {α : Type} [Finite α] (p : α → R[X][Y]) : ∃ D, ∀ a, modular_vector_condition D (p a) := by
  have one : ∀ a, ∃ D, modular_vector_condition D (p a) := by
    intro a
    refine ⟨(p a).natDegree +
      ((Finset.range ((p a).natDegree + 1)).sup fun j => ((p a).coeff j).natDegree) + 1, ?_⟩
    intro i j h
    have hj : j ≤ (p a).natDegree := le_natDegree_of_ne_zero fun h' => h (by rw [h', coeff_zero])
    have hi : i ≤ ((p a).coeff j).natDegree := le_natDegree_of_ne_zero h
    have hs : ((p a).coeff j).natDegree ≤
        (Finset.range ((p a).natDegree + 1)).sup fun j => ((p a).coeff j).natDegree :=
      Finset.le_sup (f := fun j => ((p a).coeff j).natDegree) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    omega
  choose D hD using one
  obtain ⟨N, hN⟩ := (Set.finite_range D).bddAbove
  refine ⟨N, fun a i j h => ?_⟩
  have hle : D a ≤ N := hN ⟨a, rfl⟩
  have := hD a i j h
  omega

private def exponent_polynomial_matrix {κ ι : Type} (D : ℕ) (P : κ → ι → R[X][Y]) : Matrix (κ × Fin D × Fin D) ι R :=
  fun r l => ((P r.1 l).coeff r.2.2).coeff r.2.1

private def bivariate_coefficient_array {κ : Type} (D : ℕ) (Q : κ → R[X][Y]) : κ × Fin D × Fin D → R :=
  fun r => ((Q r.1).coeff r.2.2).coeff r.2.1

private theorem map_exponent_polynomial_matrix {κ ι : Type} (D : ℕ) (P : κ → ι → R[X][Y]) (f : R →+* S) :
    (exponent_polynomial_matrix D P).map f = exponent_polynomial_matrix D fun e l => (P e l).map (mapRingHom f) := by
  ext r l
  simp only [Matrix.map_apply, exponent_polynomial_matrix, map_coeff_coeff]

private theorem map_polynomial_vector_sum {κ : Type} (D : ℕ) (Q : κ → R[X][Y]) (f : R →+* S) :
    (fun r => f (bivariate_coefficient_array D Q r)) = bivariate_coefficient_array D fun e => (Q e).map (mapRingHom f) := by
  funext r
  simp only [bivariate_coefficient_array, map_coeff_coeff]

private theorem mul_vec_eq_iff_polynomial_system {κ ι : Type} [Fintype ι] {D : ℕ} {P : κ → ι → R[X][Y]}
    {Q : κ → R[X][Y]} (hP : ∀ e l, modular_vector_condition D (P e l)) (hQ : ∀ e, modular_vector_condition D (Q e)) (t : ι → R) :
    (exponent_polynomial_matrix D P).mulVec t = bivariate_coefficient_array D Q ↔ ∀ e, Q e = ∑ l, t l • P e l := by
  have key : ∀ e i j, ((∑ l, t l • P e l).coeff j).coeff i = ∑ l, ((P e l).coeff j).coeff i * t l := by
    intro e i j
    simp only [finsetSum_coeff, coeff_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · intro h e
    ext j i
    rw [key]
    by_cases hb : i < D ∧ j < D
    · have := congrFun h (e, ⟨i, hb.1⟩, ⟨j, hb.2⟩)
      simp only [Matrix.mulVec, dotProduct, exponent_polynomial_matrix, bivariate_coefficient_array] at this
      exact this.symm
    · have h_ne_zero_368 : ((Q e).coeff j).coeff i = 0 := by
        by_contra eva_108
        exact hb (hQ e i j eva_108)
      rw [h_ne_zero_368]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      have hP0 : ((P e l).coeff j).coeff i = 0 := by
        by_contra eva_108
        exact hb (hP e l i j eva_108)
      rw [hP0, zero_mul]
  · intro h
    funext r
    simp only [Matrix.mulVec, dotProduct, exponent_polynomial_matrix, bivariate_coefficient_array]
    rw [h r.1, key]

private theorem exponent_matrix_mul_vec_eq_zero_iff {κ ι : Type} [Fintype ι] {D : ℕ} {P : κ → ι → R[X][Y]}
    (hP : ∀ e l, modular_vector_condition D (P e l)) (t : ι → R) :
    (exponent_polynomial_matrix D P).mulVec t = 0 ↔ ∀ e, 0 = ∑ l, t l • P e l := by
  have h0 : bivariate_coefficient_array D (fun _ : κ => (0 : R[X][Y])) = 0 := by
    funext r
    simp [bivariate_coefficient_array]
  rw [← h0]
  exact mul_vec_eq_iff_polynomial_system hP (fun _ => modular_vector_zero D) t

end Helpers

namespace FiberwiseLinearLifting

variable {Ω : Type u} {B : Type} [CommRing B] {k : Ω → Type} [∀ o, Field (k o)] {ev : ∀ o, B →+* k o}
  (hB : FiberwiseLinearLifting ev)
include hB

theorem common_measure_projective_identity {u v : B[X][Y]} (h : ∀ o, u.map (mapRingHom (ev o)) = v.map (mapRingHom (ev o))) : u = v := by
  ext j i
  rw [← sub_eq_zero]
  refine hB.eq_zero _ fun o => ?_
  rw [map_sub, ← map_coeff_coeff, ← map_coeff_coeff, h o, sub_self]

theorem of_forall_coeff_eval {d : ℕ} {u : B[X][Y]} (h : ∀ o, bivariate_total_degree_le_1 d (u.map (mapRingHom (ev o)))) : bivariate_total_degree_le_1 d u := by
  intro i j eva_108
  by_contra hlt
  apply eva_108
  refine hB.eq_zero _ fun o => ?_
  rw [← map_coeff_coeff]
  by_contra hne'
  exact hlt (h o i j hne')

theorem monic_of_monic_specializations {n : ℕ} {G : B[X][Y]} (h : ∀ o, (G.map (mapRingHom (ev o))).Monic)
    (hn : ∀ o, (G.map (mapRingHom (ev o))).natDegree = n) : G.Monic ∧ G.coeff n = 1 ∧ G.natDegree ≤ n := by
  have hc : ∀ o, (G.map (mapRingHom (ev o))).coeff n = 1 := fun o => by
    rw [← hn o]
    exact (h o).coeff_natDegree
  have h1 : G.coeff n = 1 := by
    ext i
    rw [← sub_eq_zero]
    refine hB.eq_zero _ fun o => ?_
    rw [map_sub, ← map_coeff_coeff, hc o]
    rcases eq_or_ne i 0 with rfl | hi <;> simp [coeff_one, *]
  have exists_weighted_homogeneous_monic_relation : G.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_
    ext i
    rw [coeff_zero]
    refine hB.eq_zero _ fun o => ?_
    rw [← map_coeff_coeff,
      Polynomial.coeff_eq_zero_of_natDegree_lt (p := G.map (mapRingHom (ev o))) (by rw [hn o]; exact hm)]
    simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n exists_weighted_homogeneous_monic_relation h1, h1, exists_weighted_homogeneous_monic_relation⟩

theorem galois_prime_set_estimate {G u : B[X][Y]} (hG : G.Monic) (h : ∀ o, G.map (mapRingHom (ev o)) ∣ u.map (mapRingHom (ev o))) :
    G ∣ u := by
  rw [← modByMonic_eq_zero_iff_dvd hG]
  refine hB.common_measure_projective_identity fun o => ?_
  rw [map_modByMonic _ hG, Polynomial.map_zero, (modByMonic_eq_zero_iff_dvd (hG.map _)).2 (h o)]

theorem exists_right_inverse_of_independent_rows {b : B} (h : ∀ o, ev o b ≠ 0) : ∃ b', b * b' = 1 := by
  obtain ⟨x, hx⟩ := hB.solve Unit Unit (fun _ _ => b) (fun _ => 1) fun o =>
    ⟨fun _ => (ev o b)⁻¹, by
      funext i
      simp [Matrix.mulVec, dotProduct, Matrix.map, h o]⟩
  exact ⟨x (), by simpa [Matrix.mulVec, dotProduct] using congrFun hx ()⟩

theorem span_finrank_bound {ι κ : Type} [Fintype ι] [Finite κ] {G c : κ → B[X][Y]} (hG : ∀ e, (G e).Monic)
    (v : κ → ι → B[X][Y])
    (h : ∀ o, ∃ t : ι → k o, ∀ e, (G e).map (mapRingHom (ev o)) ∣
      (c e).map (mapRingHom (ev o)) - ∑ l, t l • (v e l).map (mapRingHom (ev o))) :
    ∃ t : ι → B, ∀ e, G e ∣ c e - ∑ l, t l • v e l := by
  have := Fintype.ofFinite κ
  obtain ⟨D, hD⟩ := exists_uniform_modular_bound_1 fun p : κ × Option ι => p.2.elim (c p.1 %ₘ G p.1) fun l => v p.1 l %ₘ G p.1
  have hP : ∀ e l, modular_vector_condition D (v e l %ₘ G e) := fun e l => hD (e, some l)
  have hQ : ∀ e, modular_vector_condition D (c e %ₘ G e) := fun e => hD (e, none)
  have h_loc_7392 : ∀ o, ∃ x : ι → k o, ((exponent_polynomial_matrix D fun e l => v e l %ₘ G e).map (ev o)).mulVec x =
      fun r => ev o (bivariate_coefficient_array D (fun e => c e %ₘ G e) r) := by
    intro o
    obtain ⟨t, ht⟩ := h o
    refine ⟨t, ?_⟩
    rw [map_exponent_polynomial_matrix, map_polynomial_vector_sum, mul_vec_eq_iff_polynomial_system (fun e l => (hP e l).map _) (fun e => (hQ e).map _)]
    intro e
    have := (dvd_sub_sum_iff_remainder_eq ((hG e).map _) _ t _).1 (ht e)
    simpa only [map_modByMonic _ (hG e)] using this
  obtain ⟨t, ht⟩ := hB.solve _ _ _ _ h_loc_7392
  exact ⟨t, fun e => (dvd_sub_sum_iff_remainder_eq (hG e) _ _ _).2 ((mul_vec_eq_iff_polynomial_system hP hQ t).1 ht e)⟩

theorem simultaneous_modular_submodule_bound {ι κ : Type} [Fintype ι] [Finite κ] {G : κ → B[X][Y]} (hG : ∀ e, (G e).Monic)
    (v : κ → ι → B[X][Y]) (c : ℕ) (γ : Ω → Type) [∀ o, Finite (γ o)] (hγ : ∀ o, Nat.card (γ o) ≤ c)
    (U : ∀ o, γ o → Submodule (k o) (ι → k o))
    (h : ∀ o i, ∃ t : ι → k o, t ∉ U o i ∧ ∀ e, (G e).map (mapRingHom (ev o)) ∣
      ∑ l, t l • (v e l).map (mapRingHom (ev o))) :
    ∃ t : ι → B, (∀ e, G e ∣ ∑ l, t l • v e l) ∧ ∀ o i, (fun l => ev o (t l)) ∉ U o i := by
  have := Fintype.ofFinite κ
  obtain ⟨D, hD⟩ := exists_uniform_modular_bound_1 fun p : κ × ι => v p.1 p.2 %ₘ G p.1
  have hP : ∀ e l, modular_vector_condition D (v e l %ₘ G e) := fun e l => hD (e, l)
  have hme_100 : ∀ o (x : ι → k o), ((exponent_polynomial_matrix D fun e l => v e l %ₘ G e).map (ev o)).mulVec x = 0 ↔
      ∀ e, (G e).map (mapRingHom (ev o)) ∣ ∑ l, x l • (v e l).map (mapRingHom (ev o)) := by
    intro o x
    rw [map_exponent_polynomial_matrix, exponent_matrix_mul_vec_eq_zero_iff (fun e l => (hP e l).map _)]
    refine forall_congr' fun e => ?_
    rw [dvd_sum_iff_remainder_sum_zero ((hG e).map _)]
    simp only [map_modByMonic _ (hG e)]
  have hl : ∀ o i, ∃ f : Module.Dual (k o) (ι → k o), (∀ y ∈ U o i, f y = 0) ∧
      ∃ x : ι → k o, ((exponent_polynomial_matrix D fun e l => v e l %ₘ G e).map (ev o)).mulVec x = 0 ∧ f x ≠ 0 := by
    intro o i
    obtain ⟨t, htU, ht⟩ := h o i
    obtain ⟨f, hft, hfU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem htU inferInstance
    refine ⟨f, fun y hy => ?_, t, (hme_100 o t).2 ht, hft⟩
    have : f y ∈ (U o i).map f := Submodule.mem_map_of_mem hy
    rwa [hfU, Submodule.mem_bot] at this
  choose φ h_loc_11616 h_loc_20884 using hl
  obtain ⟨t, ht, h_diff_30⟩ := hB.avoid _ _ (exponent_polynomial_matrix D fun e l => v e l %ₘ G e) c γ φ hγ h_loc_20884
  exact ⟨t, fun e => (dvd_sum_iff_remainder_sum_zero (hG e) _ _).2 ((exponent_matrix_mul_vec_eq_zero_iff hP t).1 ht e),
    fun o i hmem => h_diff_30 o i (h_loc_11616 o i _ hmem)⟩

theorem polynomial_solution_of_specializations {d : ℕ} {G c : B[X][Y]} (hG : G.Monic) (T : B[X][Y] →ₗ[B] B[X][Y])
    (T' : ∀ o, (k o)[X][Y] →ₗ[k o] (k o)[X][Y])
    (hT : ∀ o q, (T q).map (mapRingHom (ev o)) = T' o (q.map (mapRingHom (ev o))))
    (h : ∀ o, ∃ q : (k o)[X][Y], bivariate_total_degree_le_1 d q ∧ G.map (mapRingHom (ev o)) ∣ c.map (mapRingHom (ev o)) - T' o q) :
    ∃ A : degree_polynomial_data d → B, G ∣ c - T (coordinate_reindex_condition A) := by
  have h_loc_7392 : ∀ o, ∃ t : degree_polynomial_data d → k o, ∀ _ : Unit, G.map (mapRingHom (ev o)) ∣
      c.map (mapRingHom (ev o)) -
        ∑ l, t l • (T (monomial l.1.2.val (monomial l.1.1.val 1))).map (mapRingHom (ev o)) := by
    intro o
    obtain ⟨q, hq, hdvd⟩ := h o
    refine ⟨bivariate_coeff_1 d q, fun _ => ?_⟩
    have hq' : T' o q = ∑ l, bivariate_coeff_1 d q l •
        (T (monomial l.1.2.val (monomial l.1.1.val 1))).map (mapRingHom (ev o)) := by
      conv_lhs => rw [← reconstruct_bivariate_coefficients_1 hq, coordinate_polynomial_eq_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, hT]
      simp [map_monomial]
    rw [← hq']
    exact hdvd
  obtain ⟨t, ht⟩ := hB.span_finrank_bound (ι := degree_polynomial_data d) (κ := Unit) (G := fun _ => G) (c := fun _ => c) (fun _ => hG)
    (fun _ l => T (monomial l.1.2.val (monomial l.1.1.val 1))) h_loc_7392
  refine ⟨t, ?_⟩
  convert ht () using 2
  rw [coordinate_polynomial_eq_sum, map_sum]
  simp only [map_smul]

theorem specialized_polynomial_divisibility {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {G : B[X][Y]} (hG : G.Monic)
    (hd : bivariate_total_degree_le_1 G.natDegree G) {v : α → B[X][Y]} (wed_100 : ∀ a, bivariate_total_degree_le_1 d (v a))
    (h : ∀ o (t : α → k o), G.map (mapRingHom (ev o)) ∣ ∑ a, t a • (v a).map (mapRingHom (ev o)) → t = 0) :
    ∃ L : α → degree_polynomial_data d → B, coefficient_family_condition L fun a => v a %ₘ G := by
  have h_loc_7392 : ∀ a o, ∃ x : degree_polynomial_data d → k o,
      (Matrix.map (fun b q => bivariate_coeff_1 d (v b %ₘ G) q : Matrix α (degree_polynomial_data d) B) (ev o)).mulVec x =
        fun b => ev o (if a = b then 1 else 0) := by
    intro a o
    have h_measurable_43 : (G.map (mapRingHom (ev o))).Monic := hG.map _
    obtain ⟨w, hw⟩ : ∃ w : α → degree_polynomial_data d → k o, ∀ b q,
        w b q = bivariate_coeff_1 d ((v b).map (mapRingHom (ev o)) %ₘ G.map (mapRingHom (ev o))) q :=
      ⟨_, fun _ _ => rfl⟩
    have exists_weighted_homogeneous_monic_relation : ∀ b, bivariate_total_degree_le_1 d ((v b).map (mapRingHom (ev o)) %ₘ G.map (mapRingHom (ev o))) := by
      intro b
      refine bivariate_total_degree_le_1.submodule_limit_model_mod_by_monic h_measurable_43 ?_ ((wed_100 b).map _)
      rw [hG.natDegree_map]
      exact hd.map _
    have hinj : LinearMap.ker (Fintype.linearCombination (k o) w) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro t ht
      apply h o t
      rw [dvd_sum_iff_remainder_sum_zero h_measurable_43]
      rw [Fintype.linearCombination_apply] at ht
      have hsum : bivariate_total_degree_le_1 d (∑ b, t b • ((v b).map (mapRingHom (ev o)) %ₘ G.map (mapRingHom (ev o)))) :=
        bivariate_total_degree_le_1.pol_100 _ fun b _ => (exists_weighted_homogeneous_monic_relation b).smul (t b)
      have htc : bivariate_coeff_1 d (∑ b, t b • ((v b).map (mapRingHom (ev o)) %ₘ G.map (mapRingHom (ev o)))) =
          ∑ b, t b • w b := by
        funext q
        simp [bivariate_coeff_1, hw, finsetSum_coeff, Finset.sum_apply]
      rw [← reconstruct_bivariate_coefficients_1 hsum, htc, ht]
      simp [coordinate_reindex_condition]
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
    refine ⟨fun q => g (Pi.single q 1) a, ?_⟩
    funext b
    have e1 : ∀ q, ev o (bivariate_coeff_1 d (v b %ₘ G) q) = w b q := fun q => by
      rw [hw, ← map_modByMonic _ hG, bivariate_coeff_map]
    have e2 : w b = Fintype.linearCombination (k o) w (Pi.single b 1) := by
      rw [Fintype.linearCombination_apply_single, one_smul]
    have spe_100 : ∑ q, w b q • (Pi.single q 1 : degree_polynomial_data d → k o) = w b := by
      funext q'
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.map, Matrix.of_apply, e1]
    calc ∑ q, w b q * g (Pi.single q 1) a = g (∑ q, w b q • Pi.single q 1) a := by
          simp [map_sum, map_smul, Finset.sum_apply]
      _ = ev o (if a = b then 1 else 0) := by
          rw [spe_100, e2, ← LinearMap.comp_apply, hg, LinearMap.id_apply, Pi.single_apply]
          split_ifs <;> simp
  choose x hx using fun a => hB.solve α (degree_polynomial_data d) _ _ (h_loc_7392 a)
  refine ⟨x, fun a b => ?_⟩
  have := congrFun (hx a) b
  simp only [Matrix.mulVec, dotProduct] at this
  rw [← this]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

end FiberwiseLinearLifting

end w_arith.scalar_extension_condition_1
