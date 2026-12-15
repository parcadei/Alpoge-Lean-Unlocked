module
public import P.JacobianSystem_M69832
public import P.SmoothHomogeneousFamily_M54617
public import P.MapAevalInt_M49809
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 w_arith.AnalyticHypotheses w_arith.AbelianHeights_1 Fintype
open scoped Nat

variable {g : ℕ}

private theorem effective_form_bounded_mono_1 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

private theorem bounded_constant_one {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem bounded_product_variables {ι : Type} {m : ℕ} (γ : Fin m → ι) :
    Bounded_1 m (∏ i, X (γ i) : MvPolynomial ι ℤ) := by
  have hX := (bombieri_lang_height_conjecture_holds_1 ι ι 1 1 0 0).2.2.1
  have := ((bombieri_lang_height_conjecture_holds_1 ι (Fin m) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun i => X (γ i))
    fun i _ => hX (γ i)).2
  simpa using this

private theorem bounded_weighted_homogeneous_component {Λ : Type} {wt : Λ → ℕ} {g : ℕ} {P : MvPolynomial Λ ℤ} (hP : Bounded_1 g P)
    (d : ℕ) : Bounded_1 g (weightedHomogeneousComponent wt d P) := by
  classical
  have hsub : (weightedHomogeneousComponent wt d P).support ⊆ P.support := by
    rw [support_weightedHomogeneousComponent]
    exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent wt d P).support,
        ((weightedHomogeneousComponent wt d P).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent wt d P).support, (P.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := ha
        rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha'
        simp [coeff_weightedHomogeneousComponent, ha'.2]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem alg_111 {K τ : Type} [Field K] {y₀ : τ → K} {g g' : ℕ} (h : g ≤ g') {z : K}
    (hz : Alg_102 g y₀ z) : Alg_102 g' y₀ z := by
  obtain ⟨P, hP0, hP, hPz⟩ := hz
  exact ⟨P, hP0, effective_form_bounded_mono_1 h hP, hPz⟩

private theorem alg_of_size_normalized_eval {G : ℕ → ℕ} (h_loc_22492 : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {Λ : Type} (x : Λ → E.K)
    {g : ℕ} (hx : ∀ l, Alg_102 g E.y (x l)) {P : MvPolynomial Λ ℤ} (hP : Bounded_1 g P) :
    Alg_102 (G g) E.y (aeval x P) :=
  (h_loc_22492 E g Λ).1 x _ hx ⟨P, 1, hP, bounded_constant_one g, by simp, by simp⟩

private theorem aeval_mem_generated_subring {Λ K : Type} [Field K] [CharZero K] (N : ℕ) (x : Λ → K)
    (P : MvPolynomial Λ ℤ) : aeval x P ∈ generated_subring_at_level N x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

private theorem exists_linear_combination_powers_eq_one {A θ : Type} [CommRing A] [Fintype θ] (t : θ → A)
    (hlo_136 : Ideal.span (Set.range t) = ⊤) (n : ℕ) : ∃ u : θ → A, ∑ a, u a * t a ^ n = 1 := by
  have h1 : Ideal.span (Set.range fun a => t a ^ n) = ⊤ := by
    rw [← Ideal.span_pow_eq_top _ hlo_136 n, ← Set.range_comp]
    rfl
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)


theorem polynomial_generators_relation {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : Num_100 G) (hA : polynomial_growth_condition_2 G) {s : ℕ}
    (log_height_le_of_size_bound : weighted_tuple_condition_1 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded_1 s (H i)) (h_ne_zero_173 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (lie_103 : 0 < N) (hN : (G^[25] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (wt : Λ → ℕ) (hwt : ∀ l, wt l ≤ s)
    (hgr : ∀ F : MvPolynomial Λ ℤ, aeval w F = 0 → ∀ d, aeval w (weightedHomogeneousComponent wt d F) = 0)
    (σ : K →+* K) (h_loc_17423 : ∀ l, σ (algebraMap R K (w l)) = 2 ^ wt l * algebraMap R K (w l))
    (h_loc_4598 : ∀ a, σ (y a) = y a)
    {θ : Type} [Fintype θ] (t : θ → Λ) (ht : ∀ a, wt (t a) = 1)
    (hlo_136 : ∀ i, Ideal.span (Set.range fun a => algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (w (t a))) = ⊤) (m : ℕ)
    (hm : m ≤ G^[21] s) (hp : ∀ i, Module.Projective (localization_relation_of_weighted_sum_eq_zero K (D i)) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (D i)) y m)) :
    ∃ (L d : ℕ) (V : Fin L → (Fin m → ι) → MvPolynomial Λ ℤ)
      (l : ∀ i, Fin L → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (D i)) y m →ₗ[localization_relation_of_weighted_sum_eq_zero K (D i)] localization_relation_of_weighted_sum_eq_zero K (D i)),
      L ≤ G^[40] s ∧ d ≤ G^[40] s ∧ (∀ j γ, Bounded_1 (G^[40] s) (V j γ) ∧ (V j γ).IsWeightedHomogeneous wt d) ∧
      (∀ i j γ, l i j ⟨relation_term_combination y γ, monomial_mem_span_1 _ _ _⟩ = algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (aeval w (V j γ))) ∧
      ∀ i, ∃ t' : Fin L → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (D i)) y m, ∀ u, u = ∑ j, l i j u • t' j := by
  classical
  obtain ⟨⟨⟨-, h_loc_22492, -⟩, -⟩, -, ⟨-, -, h_loc_13674, -⟩⟩ := hA
  obtain ⟨τ, _, y₀, h₀, h_loc_13229, hcard, hsz'⟩ := log_height_le_of_size_bound
  let E : FinitelyIndexedField := FinitelyIndexedField.mk K τ y₀ h₀
  set x : Λ → K := fun l => algebraMap R K (w l) with h_arg_1444
  have hx : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval x P := fun P =>
    (aeval_algebraMap_apply K w P).symm
  have hxs : ∀ l, Alg_102 s y₀ (x l) := fun l => hsz' (Sum.inl l)
  have uniform_points_of_torsion_orbit_sum : ∀ a, Alg_102 s y₀ (y a) := fun a => hsz' (Sum.inr a)
  have h_le_4309 : Fintype.card Λ ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have h_le_7038 : Fintype.card ι ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have it : ∀ n, G (G^[n] s) = G^[n + 1] s := fun n => (Function.iterate_succ_apply' G n s).symm
  have up : ∀ {i j : ℕ} {z : ℕ}, z ≤ G^[i] s → i ≤ j → z ≤ G^[j] s := fun hz hij => hG.up hz hij
  have hs : ∀ n, s ≤ G^[n] s := fun n => hG.le_iterate_of_growth n s
  have hmono : ∀ γ : Fin m → ι, Alg_102 (G^[22] s) y₀ (relation_term_combination y γ) := by
    intro γ
    rw [← it 21]
    exact (h_loc_22492 E (G^[21] s) ι).1 y _ (fun a => alg_111 (hs 21) (uniform_points_of_torsion_orbit_sum a))
      ⟨∏ i, X (γ i), 1, effective_form_bounded_mono_1 hm (bounded_product_variables γ), bounded_constant_one _, by simp,
        by simp [relation_term_combination, map_prod]⟩
  have h_mem_738 : Fintype.card (Fin m → ι) ≤ G^[22] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.pow_le_span_bounded_monomials (h_le_7038.trans (hs 21)) hm
  have hfx : ∀ n, E.Inv_100 (G^[n] s) x := fun n =>
    ⟨h_loc_13229.trans (hs n), h_le_4309.trans (hs n), fun l => alg_111 (hs n) (hxs l)⟩
  let v₁ : (Fin m → ι) × Unit → K := fun p => relation_term_combination y p.1
  have h_loc_6816 : E.Inv_100 (G^[22] s) v₁ :=
    ⟨h_loc_13229.trans (hs 22), by simpa [Fintype.card_prod] using h_mem_738, fun p => hmono p.1⟩
  obtain ⟨b₁, h_loc_14199, h_arg_8662, h_arg_7367⟩ := h_loc_13674 E (G^[22] s) Λ (Fin m → ι) Unit x v₁ (hfx 22) h_loc_6816 h_mem_738
  have h_loc_2579 : ∀ i j, Bounded_1 (G^[23] s) (b₁ i j) := fun i j => by rw [← it 22]; exact h_loc_14199 i j
  let v₂ : (Fin m → ι) × Fin (G (G^[22] s)) → K := fun p => aeval x (b₁ p.2 p.1)
  have h_loc_826 : E.Inv_100 (G^[24] s) v₂ := by
    refine ⟨h_loc_13229.trans (hs 24), ?_, fun p => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, it 22]
      exact hG.mat_101 (up h_mem_738 (by norm_num)) le_rfl
    · rw [← it 23]
      exact alg_of_size_normalized_eval h_loc_22492 E x (fun l => alg_111 (hs 23) (hxs l)) (h_loc_2579 _ _)
  obtain ⟨c, h_loc_13642, h_arg_9712, hlo_155⟩ :=
    h_loc_13674 E (G^[24] s) Λ (Fin m → ι) (Fin (G (G^[22] s))) x v₂ (hfx 24) h_loc_826 (up h_mem_738 (by norm_num))
  have h_le_4959 : ∀ i j, Bounded_1 (G^[25] s) (c i j) := fun i j => by rw [← it 24]; exact h_loc_13642 i j
  have hR : ∀ (N : ℕ) (r : R), algebraMap R K r ∈ generated_subring_at_level N x := fun N r => by
    obtain ⟨P, rfl⟩ := hw r
    rw [hx]
    exact aeval_mem_generated_subring N x P
  have h_loc_18512 : ∀ j, indexed_coordinate_family_condition R y m fun γ => aeval x (c j γ) := by
    intro j b hb
    obtain ⟨z, hz⟩ := h_arg_7367 (G (G^[22] s))! (Nat.factorial_ne_zero _) dvd_rfl
      (fun γ => ⟨_, hR _ (b γ)⟩) (fun _ => by simpa [v₁] using hb)
    calc ∑ γ, algebraMap R K (b γ) * aeval x (c j γ)
        = ∑ γ, (∑ k, (z k : K) * aeval x (b₁ k γ)) * aeval x (c j γ) :=
          Finset.sum_congr rfl fun γ _ => by rw [← hz γ]
      _ = ∑ k, (z k : K) * ∑ γ, aeval x (c j γ) * v₂ (γ, k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => by ring
      _ = 0 := by simp only [h_arg_9712 j, mul_zero, Finset.sum_const_zero]
  set D₀ := s * G^[25] s + 1 with h_loc_8654
  let T := Fin (G (G^[24] s)) × Fin D₀ × Set.range t
  let linear_projection_condition : T → (Fin m → ι) → MvPolynomial Λ ℤ := fun q γ =>
    X (q.2.2 : Λ) ^ (D₀ - q.2.1) * weightedHomogeneousComponent wt q.2.1 (c q.1 γ)
  let eT := Fintype.equivFin T
  let V : Fin (Fintype.card T) → (Fin m → ι) → MvPolynomial Λ ℤ := fun j => linear_projection_condition (eT.symm j)
  have h_loc_24362 : ∀ j, indexed_coordinate_family_condition R y m fun γ => algebraMap R K (aeval w (V j γ)) := by
    intro j
    have := (weighted_evaluation_under_scaling hw σ h_loc_17423 h_loc_4598 (h_loc_18512 (eT.symm j).1) (eT.symm j).2.1).expansion_const_mul
      (x (eT.symm j).2.2 ^ (D₀ - (eT.symm j).2.1))
    simpa [hx, V, linear_projection_condition] using this
  have h_mem_1416 : ∀ j γ, aeval x (c j γ) = ∑ d' : Fin D₀, aeval x (weightedHomogeneousComponent wt d' (c j γ)) := by
    intro j γ
    rw [← map_sum, Fin.sum_univ_eq_sum_range (fun d => weightedHomogeneousComponent wt d (c j γ)) D₀,
      sum_weighted_components_eq_self _ fun a ha => ?_]
    have := weight_le_mul_total_degree hwt ha
    have h2 := Nat.mul_le_mul_left s (h_le_4959 j γ).1
    omega
  have hD0 : ∀ i, D i ≠ 0 := by
    intro i h0
    have := congrArg (algebraMap R K) (hD i)
    rw [h0, map_zero, map_mul, map_natCast, hx] at this
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => h_ne_zero_173 i (hinj (by rw [h, map_zero]))
    exact mul_ne_zero (by exact_mod_cast lie_103.ne') hHK this.symm
  have hgen : ∀ i, ∀ a : (Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K (D i), (∀ b : (Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K (D i),
      ∑ γ, (b γ : K) * relation_term_combination y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
      ∃ z : Fin (Fintype.card T) → localization_relation_of_weighted_sum_eq_zero K (D i), ∀ γ,
        (a γ : K) = ∑ j, (z j : K) * algebraMap R K (aeval w (V j γ)) := by
    intro i a ha
    have h_loc_18421 : algebraMap R K (D i) = (N : K) * aeval x (H i) := by rw [hD, map_mul, map_natCast, hx]
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => h_ne_zero_173 i (hinj (by rw [h, map_zero]))
    have analytic_extension_condition_14 : (N : K) ≠ 0 := by exact_mod_cast lie_103.ne'
    have h_mem_583 : (algebraMap R K (D i))⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero K (D i) := Algebra.subset_adjoin rfl
    have h_loc_3586 : (N : K)⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero K (D i) := by
      have e : (N : K)⁻¹ = aeval x (H i) * (algebraMap R K (D i))⁻¹ := by
        rw [h_loc_18421]; field_simp
      rw [e, ← hx]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) h_mem_583
    have h_mem_1847 : (aeval x (H i))⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero K (D i) := by
      have e : (aeval x (H i))⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
        rw [h_loc_18421]; field_simp
      rw [e]
      exact mul_mem (natCast_mem _ N) h_mem_583
    have hle : ∀ z ∈ generated_subring_at_level N x, z ∈ localization_relation_of_weighted_sum_eq_zero K (D i) := by
      intro z hz
      refine (Subring.closure_le (t := (localization_relation_of_weighted_sum_eq_zero K (D i)).toSubring)).2 ?_ hz
      rintro _ (rfl | ⟨l, rfl⟩)
      · exact h_loc_3586
      · exact Subalgebra.algebraMap_mem _ (w l)
    have hcoe : ∀ r : R, ((algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) r : localization_relation_of_weighted_sum_eq_zero K (D i)) : K) = algebraMap R K r := fun r => rfl
    have h1 : ∀ k, ∑ γ, (a γ : K) * v₂ (γ, k) = 0 := by
      intro k
      have := ha (fun γ => algebraMap R _ (aeval w (b₁ k γ))) (by
        simp only [hcoe, hx]
        exact h_arg_8662 k ())
      rw [← this]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hcoe, hx, mul_comm]
    obtain ⟨e, r, hr⟩ := exists_power_clearing_denominators hinj (hD0 i) a
    have ha' : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) ∈ generated_subring_at_level N x := fun γ =>
      mul_mem (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) e) (hR N (r γ))
    have com_102 : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) = aeval x (H i) ^ e * a γ := fun γ => by
      rw [hr, h_loc_18421, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ analytic_extension_condition_14, one_pow, one_mul]
    obtain ⟨z, hz⟩ := hlo_155 N lie_103.ne' (by rw [it 24]; exact hN) (fun γ => ⟨_, ha' γ⟩) (fun k => by
      simp only [com_102]
      simp_rw [mul_assoc, ← Finset.mul_sum, h1 k, mul_zero])
    have h_loc_12334 : Ideal.span (Set.range fun l : Set.range t => algebraMap R (localization_relation_of_weighted_sum_eq_zero K (D i)) (w l)) = ⊤ := by
      rw [← hlo_136 i]
      congr 1
      ext u
      constructor
      · rintro ⟨⟨_, a₀, rfl⟩, rfl⟩
        exact ⟨a₀, rfl⟩
      · rintro ⟨a₀, rfl⟩
        exact ⟨⟨_, a₀, rfl⟩, rfl⟩
    choose u hu using fun d' : Fin D₀ => exists_linear_combination_powers_eq_one _ h_loc_12334 (D₀ - d')
    have hu' : ∀ d' : Fin D₀, ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') = 1 := fun d' => by
      simpa using congrArg Subtype.val (hu d')
    let h_loc_9503 : T → localization_relation_of_weighted_sum_eq_zero K (D i) := fun q =>
      (⟨_, h_mem_1847⟩ : localization_relation_of_weighted_sum_eq_zero K (D i)) ^ e * ⟨z q.1, hle _ (z q.1).2⟩ * u q.2.1 q.2.2
    refine ⟨fun j => h_loc_9503 (eT.symm j), fun γ => ?_⟩
    have key : (a γ : K) = (aeval x (H i))⁻¹ ^ e * ∑ j, (z j : K) * ∑ d' : Fin D₀,
        aeval x (weightedHomogeneousComponent wt d' (c j γ)) * ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') := by
      simp_rw [hu', mul_one, ← h_mem_1416, ← hz γ]
      change _ = _ * ((N : K)⁻¹ ^ e * algebraMap R K (r γ))
      rw [com_102, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hHK, one_pow, one_mul]
    calc (a γ : K) = _ := key
      _ = ∑ q : Fin (G (G^[24] s)) × Fin D₀ × Set.range t, (h_loc_9503 q : K) * algebraMap R K (aeval w (linear_projection_condition q γ)) := by
        simp only [hx, linear_projection_condition, h_loc_9503]
        simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast
        simp only [map_mul, map_pow, aeval_X]
        ring
      _ = _ := (Equiv.sum_comp eT.symm _).symm
  choose l hl hsplit using fun i => by
    haveI := hp i
    exact relations_generated_after_base_change hinj (hD0 i) (fun j γ => aeval w (V j γ)) h_loc_24362 (hgen i)
  have h_le_7912 : D₀ ≤ G^[27] s := by
    have h1 : s * G^[25] s ≤ G^[26] s := hG.mat_101 (hs 25) le_rfl
    have h2 : 1 ≤ G^[26] s := by have := hG.add_le_iterate_succ_of_le_iterate_2 26 s; omega
    exact hG.lev_100 h1 h2
  have h_loc_25005 : Fintype.card T ≤ G^[29] s := by
    have hθ : Fintype.card (Set.range t) ≤ s :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans h_le_4309
    show Fintype.card (Fin (G (G^[24] s)) × Fin D₀ × Set.range t) ≤ _
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [it 24]
    have h3 : D₀ * Fintype.card (Set.range t) ≤ G^[28] s := hG.mat_101 h_le_7912 (hθ.trans (hs 27))
    exact hG.mat_101 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) h3
  refine ⟨Fintype.card T, D₀, V, l, up h_loc_25005 (by norm_num), up h_le_7912 (by norm_num), fun j γ => ⟨?_, ?_⟩, hl,
    hsplit⟩
  · have h_loc_3096 := (bombieri_lang_height_conjecture_holds_1 Λ Λ 1 1 (X ((eT.symm j).2.2 : Λ)) 0).2.2.2.2.2.2.2.1
      ((bombieri_lang_height_conjecture_holds_1 Λ Λ 1 1 0 0).2.2.1 _) (D₀ - (eT.symm j).2.1)
    have hmul := (bombieri_lang_height_conjecture_holds_1 Λ Λ ((D₀ - (eT.symm j).2.1) * 1) (G^[25] s) (X ((eT.symm j).2.2 : Λ) ^
      (D₀ - (eT.symm j).2.1))
      (weightedHomogeneousComponent wt (eT.symm j).2.1 (c (eT.symm j).1 γ))).2.2.2.2.2.2.1 h_loc_3096
      (bounded_weighted_homogeneous_component (wt := wt) (h_le_4959 (eT.symm j).1 γ) (eT.symm j).2.1)
    refine effective_form_bounded_mono_1 ?_ hmul
    have h4 : (D₀ - (eT.symm j).2.1) * 1 ≤ G^[27] s := by rw [mul_one]; exact (Nat.sub_le _ _).trans h_le_7912
    exact up (hG.lev_100 h4 (hG.iterate_le_size_add_mul (by norm_num) le_rfl)) (by norm_num)
  · obtain ⟨a₀, ha₀⟩ := (eT.symm j).2.2.2
    have hX := ((isWeightedHomogeneous_X (R := ℤ) wt ((eT.symm j).2.2 : Λ)).pow (D₀ - (eT.symm j).2.1)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous ((eT.symm j).2.1 : ℕ) (c (eT.symm j).1 γ))
    convert hX using 1
    rw [← ha₀, ht, smul_eq_mul, mul_one]
    have := (eT.symm j).2.1.2
    omega

end w_arith.AbelianHeights_1.PolynomialRelations_11
