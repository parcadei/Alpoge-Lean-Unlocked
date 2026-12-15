module

public import P.SquareCornerBounds_M95223

@[expose] public section

open Set Filter Topology

namespace Ari_102

namespace RealBounds

theorem exists_geodesic_ultralimit {P : ℕ → Type} (G : ∀ n, GeodesicTensorFunctional (P n)) (o : ∀ n, P n)
    (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : GeodesicTensorFunctional Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.exists_iterate_stable_prime_subset p q r) = (G n).exists_iterate_stable_prime_subset (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  obtain ⟨F, hF, -⟩ := MonotoneTensorFunctional.exists_pointwise_approximation 𝒰 (fun n => (G n).toMonotoneTensorFunctional.exi_108 fun q : Q => q.1 n)
    fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ => ⟨b + b', Eventually.of_forall fun n => by
      have := (G n).dist_triangle_1 (p n) (o n) (q n)
      rw [(G n).dist_comm_1 (p n) (o n)] at this
      simp only [MonotoneTensorFunctional.pullback_distance]
      linarith [hb n, hb' n]⟩
  have hg : ∀ (p q : Q) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ∃ b, ∀ n, (G n).d (o n) ((G n).exists_iterate_stable_prime_subset (p.1 n) (q.1 n) r) ≤ b := by
    rintro ⟨p, b, hb⟩ ⟨q, b', hb'⟩ r hr
    refine ⟨b + (b + b'), fun n => ?_⟩
    have h1 := (G n).dist_triangle_1 (o n) (p n) ((G n).exists_iterate_stable_prime_subset (p n) (q n) r)
    have h2 := (G n).dist_triangle_1 (p n) (o n) (q n)
    have h3 := mul_le_of_le_one_left ((G n).degree_nonneg_of_frame (p n) (q n)) hr.2
    rw [((G n).dist_interpolate_2 _ _ r hr).1] at h1
    rw [(G n).dist_comm_1 (p n) (o n)] at h2
    linarith [hb n, hb' n]
  let exists_iterate_stable_prime_subset : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).exists_iterate_stable_prime_subset (p.1 n) (q.1 n) r, hg p q r hr⟩ else p
  have hπ : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (exists_iterate_stable_prime_subset p q r).1 n = (G n).exists_iterate_stable_prime_subset (p.1 n) (q.1 n) r :=
    fun n p q r hr => by simp only [exists_iterate_stable_prime_subset, hr, ↓reduceDIte]
  have hd : ∀ p q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa using MonotoneTensorFunctional.tendsto_distance_of_pointwise hF p q
  refine ⟨Q, ⟨F, exists_iterate_stable_prime_subset, fun p q r hr => ?_⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩,
    hπ, hd⟩
  have e := fun n => (G n).dist_interpolate_2 (p.1 n) (q.1 n) r hr
  refine ⟨tendsto_nhds_unique (hd p (exists_iterate_stable_prime_subset p q r)) ?_, tendsto_nhds_unique (hd (exists_iterate_stable_prime_subset p q r) q) ?_⟩
  · simpa only [hπ _ p q r hr, fun n => (e n).1] using (hd p q).const_mul r
  · simpa only [hπ _ p q r hr, fun n => (e n).2] using (hd p q).const_mul (1 - r)

variable {Λ P : Type} {pos : Λ → double_block_equiv} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def exists_valuation_extension_adjoin (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem normalized_value_mem_unit_interval (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : exists_valuation_extension_adjoin R t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem normalized_sub_mul_two_radius (hR : 0 < R) (s t : ℝ) : (exists_valuation_extension_adjoin R s - exists_valuation_extension_adjoin R t) * (2 * R) = s - t := by
  rw [exists_valuation_extension_adjoin, exists_valuation_extension_adjoin, ← sub_div, div_mul_cancel₀ _ (by positivity)]
  ring

theorem valuation_extension_self (hR : 0 < R) : exists_valuation_extension_adjoin R R = 1 := by
  rw [exists_valuation_extension_adjoin, div_eq_one_iff_eq (by positivity)]
  ring

theorem fraction_field_image_neg : exists_valuation_extension_adjoin R (-R) = 0 := by
  simp [exists_valuation_extension_adjoin]

theorem dist_sq_eq_symm_integral (hR : 0 < R) (a b : double_block_equiv) :
    dist a b ^ 2 =
      (2 * R) ^ 2 * ((exists_valuation_extension_adjoin R (a 0) - exists_valuation_extension_adjoin R (b 0)) ^ 2 + (exists_valuation_extension_adjoin R (a 1) - exists_valuation_extension_adjoin R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← normalized_sub_mul_two_radius hR (a 0), ← normalized_sub_mul_two_radius hR (a 1)]
  ring

noncomputable def exists_scaled_comparison_maps (G : GeodesicTensorFunctional P) (k : Bool → Bool → P) (R : ℝ) (a : double_block_equiv) : P :=
  four_point_interpolation G (k false false) (k true false) (k true true) (k false true) (exists_valuation_extension_adjoin R (a 0)) (exists_valuation_extension_adjoin R (a 1))

def bounded_embedding_set (pos : Λ → double_block_equiv) (c : Bool → Bool → Λ) (G : GeodesicTensorFunctional P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem idempotent_glue_mul_injective {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h0 := congrArg (fun x => pos x 0) h
  have h1 := congrArg (fun x => pos x 1) h
  cases i <;> cases j <;> cases i' <;> cases j' <;> simp [hc] at h0 h1 ⊢ <;> linarith

theorem bounded_embedding_set.idempotent_glue_mul {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι) (i j : Bool) {p : Λ}
    (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) :=
  h _ _ fun i' j' he => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := idempotent_glue_mul_injective hR hc h1
    exact hp h2

theorem corner_distance_formula (i j : Bool) (a : double_block_equiv) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 *
      (((if i then 1 else 0) - exists_valuation_extension_adjoin R (a 0)) ^ 2 + ((if j then 1 else 0) - exists_valuation_extension_adjoin R (a 1)) ^ 2) := by
  rw [dist_sq_eq_symm_integral hR, hc]
  cases i <;> cases j <;> simp [valuation_extension_self hR, fraction_field_image_neg]

theorem bounded_embedding_set.max_101 {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι) {i j i' j' : Bool}
    (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.idempotent_glue_mul hR hc i j fun he => ?_).trans
    ((pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_)
  · obtain ⟨rfl, rfl⟩ := idempotent_glue_mul_injective hR hc he
    cases i <;> cases j <;> simp at hij
  · rw [corner_distance_formula hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [valuation_extension_self hR, fraction_field_image_neg] at hij ⊢

private theorem bounded_embedding_set.bounded_embedding_mixed_indices {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι) (i j i' j' : Bool)
    (hij : (i == i') ≠ (j == j') := by decide) : G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R :=
  h.max_101 hR hc hij

theorem bounded_embedding_set.comparison_map_dist_le {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι) {a a' : double_block_equiv}
    (ha : ∀ i, |a i| ≤ R) (ha' : ∀ i, |a' i| ≤ R) :
    G.d (exists_scaled_comparison_maps G (fun i j => ι (c i j)) R a) (exists_scaled_comparison_maps G (fun i j => ι (c i j)) R a') ≤
      |a 0 - a' 0| + |a 1 - a' 1| := by
  have e : ∀ s t, |exists_valuation_extension_adjoin R s - exists_valuation_extension_adjoin R t| * (2 * R) = |s - t| := fun s t => by
    rw [← normalized_sub_mul_two_radius hR s t, abs_mul, abs_of_pos (mul_pos two_pos hR)]
  rw [← e (a 0), ← e (a 1)]
  exact quadrilateral_distance_bound_1 (h.bounded_embedding_mixed_indices hR hc false false true false)
    (h.bounded_embedding_mixed_indices hR hc true false true true) (h.bounded_embedding_mixed_indices hR hc true true false true)
    (h.bounded_embedding_mixed_indices hR hc false true false false) (normalized_value_mem_unit_interval hR (ha 0)) (normalized_value_mem_unit_interval hR (ha 1))
    (normalized_value_mem_unit_interval hR (ha' 0)) (normalized_value_mem_unit_interval hR (ha' 1))

theorem bounded_embedding_set.bounded_lattice_coordinates {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) +
      G.d (ι (c true false)) (ι (c false true)))
    {a : double_block_equiv} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (exists_scaled_comparison_maps G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq := quadrilateral_distance_bound G.toMonotoneTensorFunctional (h.bounded_embedding_mixed_indices hR hc false false true false)
    (h.bounded_embedding_mixed_indices hR hc true false true true) (h.bounded_embedding_mixed_indices hR hc true true false true)
    (h.bounded_embedding_mixed_indices hR hc false true false false) (by rw [G.dist_comm_1 (ι (c false false))]; linarith)
  have key : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 * (((if i then 1 else 0) -
      exists_valuation_extension_adjoin R (pos p 0)) ^ 2 + ((if j then 1 else 0) - exists_valuation_extension_adjoin R (pos p 1)) ^ 2) := fun i j => by
    rw [← corner_distance_formula hR hc]
    by_cases hp' : p = c (!i) (!j)
    · subst hp'
      rw [corner_distance_formula hR hc, hc (!i) (!j)]
      cases i <;> cases j <;> simp [valuation_extension_self hR, fraction_field_image_neg, G.dist_comm_1 (ι (c true true)),
        G.dist_comm_1 (ι (c false true)), sq.ac, sq.norm_sq_mul_pow_le_sum_of_squares] <;> nlinarith
    · exact pow_le_pow_left₀ (G.degree_nonneg_of_frame _ _) (h.idempotent_glue_mul hR hc i j hp') 2
  simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte] at key
  obtain ⟨⟨mem_level_three_of_related, mul_ad_eq_zero_of_weights⟩, analytic_growth_bound_of_local_estimates, dot_product_ad_eq⟩ := key
  refine (sq_eq_sq₀ (G.degree_nonneg_of_frame _ _) dist_nonneg).1 ?_
  rw [dist_sq_eq_symm_integral hR]
  exact sq.square_corner_estimate ⟨by linarith, by linarith, by linarith, by linarith⟩ (normalized_value_mem_unit_interval hR (hp 0))
    (normalized_value_mem_unit_interval hR (hp 1)) (normalized_value_mem_unit_interval hR (ha 0)) (normalized_value_mem_unit_interval hR (ha 1))

theorem bounded_embedding_set.bound {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases hp : p = c true true
  · subst hp
    linarith [G.dist_triangle_1 (ι (c false false)) (ι (c true false)) (ι (c true true)),
      h.bounded_embedding_mixed_indices hR hc false false true false, h.bounded_embedding_mixed_indices hR hc true false true true,
      dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.idempotent_glue_mul hR hc false false hp]

theorem bounded_embedding_limit {P : ℕ → Type} (G : ∀ n, GeodesicTensorFunctional (P n)) (ι : ∀ n, Λ → P n)
    (h : ∀ n, bounded_embedding_set pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) +
        (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : double_block_equiv} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (exists_scaled_comparison_maps (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hlift, hπ, hlim⟩ := exists_geodesic_ultralimit G (fun n => ι n (c false false))
    (hyperfilter ℕ)
  choose ι' hι' using fun l => hlift (fun n => ι n l) ⟨_, fun n => (h n).bound hR hc l⟩
  have hd' : ∀ l m, Tendsto (fun n => (G n).d (ι n l) (ι n m)) (hyperfilter ℕ)
      (𝓝 (H.d (ι' l) (ι' m))) := fun l m => by
    simpa only [hι'] using hlim (ι' l) (ι' m)
  have hS : bounded_embedding_set pos c H ι' := fun l m hlm => le_of_tendsto' (hd' l m) fun n => h n l m hlm
  have hdiag := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := 4 * √2 * R)).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop))
    ((hd' _ _).add (hd' _ _)) hd
  rw [sub_zero] at hdiag
  have key := hlim (exists_scaled_comparison_maps H (fun i j => ι' (c i j)) R a) (ι' p)
  rw [hS.bounded_lattice_coordinates hR hc hdiag ha hp] at key
  simpa only [exists_scaled_comparison_maps, four_point_interpolation, hπ, hι', normalized_value_mem_unit_interval hR (ha 0), normalized_value_mem_unit_interval hR (ha 1)] using key

end

end RealBounds

end Ari_102
