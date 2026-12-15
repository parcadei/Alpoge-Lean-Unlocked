module

public import P.SquareCornerBounds_M95223

@[expose] public section

open Set Filter Topology

namespace Ari_102

namespace RealBounds

theorem exists_geodesic_ultralimit {P : ℕ → Type} (G : ∀ n, GeodesicTensorFunctional (P n)) (o : ∀ n, P n) (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : GeodesicTensorFunctional Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.exists_iterate_stable_prime_subset p q r) = (G n).exists_iterate_stable_prime_subset (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  classical
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  have bdd : ∀ p q : Q, ∃ b, ∀ n, (G n).d (p.1 n) (q.1 n) ≤ b := fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ =>
    ⟨b + b', fun n => ((G n).dist_triangle_1 _ (o n) _).trans (add_le_add ((G n).dist_comm_1 _ _ ▸ hb n) (hb' n))⟩
  obtain ⟨F, hF, -⟩ := MonotoneTensorFunctional.exists_pointwise_approximation 𝒰 (fun n => (G n).exi_108 fun q : Q => q.1 n) fun p q =>
    (bdd p q).imp fun b hb => .of_forall fun n => by rw [MonotoneTensorFunctional.pullback_distance]; exact hb n
  have lim : ∀ p q : Q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa only [MonotoneTensorFunctional.pullback_distance] using MonotoneTensorFunctional.tendsto_distance_of_pointwise hF p q
  have h_loc_11714 : ∀ p q : Q, ∀ r ∈ Icc (0 : ℝ) 1, ∃ b, ∀ n, (G n).d (o n) ((G n).exists_iterate_stable_prime_subset (p.1 n) (q.1 n) r) ≤ b :=
    fun p q r hr => by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := bdd p q
      refine ⟨b + b', fun n => ((G n).dist_triangle_1 _ (p.1 n) _).trans (add_le_add (hb n) ?_)⟩
      rw [((G n).dist_interpolate_2 _ _ r hr).1]
      exact (mul_le_of_le_one_left ((G n).degree_nonneg_of_frame _ _) hr.2).trans (hb' n)
  let exists_iterate_stable_prime_subset : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).exists_iterate_stable_prime_subset (p.1 n) (q.1 n) r, h_loc_11714 p q r hr⟩ else p
  have h_loc_17783 : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (exists_iterate_stable_prime_subset p q r).1 n = (G n).exists_iterate_stable_prime_subset (p.1 n) (q.1 n) r := fun n p q r hr => by
    simp only [exists_iterate_stable_prime_subset, dite_eq_left hr]
  refine ⟨Q, ⟨F, exists_iterate_stable_prime_subset, fun p q r hr => ⟨?_, ?_⟩⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩, h_loc_17783, lim⟩
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul r).congr fun n => ?_)
    rw [h_loc_17783 n p q r hr, ((G n).dist_interpolate_2 _ _ r hr).1]
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul (1 - r)).congr fun n => ?_)
    rw [h_loc_17783 n p q r hr, ((G n).dist_interpolate_2 _ _ r hr).2]

variable {Λ P : Type} {pos : Λ → double_block_equiv} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def exists_valuation_extension_adjoin (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem normalized_value_mem_unit_interval (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : exists_valuation_extension_adjoin R t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [(abs_le.1 ht).1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 ht).2])⟩

theorem normalized_sub_mul_two_radius (hR : 0 < R) (s t : ℝ) : (exists_valuation_extension_adjoin R s - exists_valuation_extension_adjoin R t) * (2 * R) = s - t := by
  unfold exists_valuation_extension_adjoin; field_simp; ring

theorem valuation_extension_self (hR : 0 < R) : exists_valuation_extension_adjoin R R = 1 := by
  unfold exists_valuation_extension_adjoin; field_simp; ring

theorem fraction_field_image_neg : exists_valuation_extension_adjoin R (-R) = 0 := by simp [exists_valuation_extension_adjoin]

theorem dist_sq_eq_symm_integral (hR : 0 < R) (a b : double_block_equiv) :
    dist a b ^ 2 = (2 * R) ^ 2 * ((exists_valuation_extension_adjoin R (a 0) - exists_valuation_extension_adjoin R (b 0)) ^ 2 + (exists_valuation_extension_adjoin R (a 1) - exists_valuation_extension_adjoin R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← normalized_sub_mul_two_radius hR (a 0),
    ← normalized_sub_mul_two_radius hR (a 1)]
  ring

noncomputable def exists_scaled_comparison_maps (G : GeodesicTensorFunctional P) (k : Bool → Bool → P) (R : ℝ) (a : double_block_equiv) : P :=
  four_point_interpolation G (k false false) (k true false) (k true true) (k false true) (exists_valuation_extension_adjoin R (a 0)) (exists_valuation_extension_adjoin R (a 1))

def bounded_embedding_set (pos : Λ → double_block_equiv) (c : Bool → Bool → Λ) (G : GeodesicTensorFunctional P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem idempotent_glue_mul_injective {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h' := (hc i j).symm.trans ((congrArg pos h).trans (hc i' j'))
  have h0 : (if i then R else -R) = if i' then R else -R := congrArg (· 0) h'
  have h1 : (if j then R else -R) = if j' then R else -R := congrArg (· 1) h'
  constructor
  · cases i <;> cases i' <;> simp at h0 ⊢ <;> linarith
  · cases j <;> cases j' <;> simp at h1 ⊢ <;> linarith

theorem bounded_embedding_set.idempotent_glue_mul {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι) (i j : Bool) {p : Λ} (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) := by
  refine h _ _ fun i' j' he => hp ?_
  obtain ⟨rfl, rfl⟩ := idempotent_glue_mul_injective hR hc (congrArg Prod.fst he)
  exact congrArg Prod.snd he

theorem corner_distance_formula (i j : Bool) (a : double_block_equiv) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 * (((if i then 1 else 0) - exists_valuation_extension_adjoin R (a 0)) ^ 2 + ((if j then 1 else 0) - exists_valuation_extension_adjoin R (a 1)) ^ 2) := by
  rw [dist_sq_eq_symm_integral hR, hc]
  cases i <;> cases j <;> simp [valuation_extension_self hR, fraction_field_image_neg]

theorem bounded_embedding_set.max_101 {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι) {i j i' j' : Bool} (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.idempotent_glue_mul hR hc i j fun he => hij ?_).trans (le_of_sq_le_sq ?_ (by positivity))
  · obtain ⟨rfl, rfl⟩ := idempotent_glue_mul_injective hR hc he
    cases i <;> cases j <;> rfl
  · rw [corner_distance_formula hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [valuation_extension_self hR, fraction_field_image_neg] at hij ⊢

theorem bounded_embedding_set.comparison_map_dist_le {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι) {a a' : double_block_equiv} (ha : ∀ i, |a i| ≤ R)
    (ha' : ∀ i, |a' i| ≤ R) :
    G.d (exists_scaled_comparison_maps G (fun i j => ι (c i j)) R a) (exists_scaled_comparison_maps G (fun i j => ι (c i j)) R a') ≤ |a 0 - a' 0| + |a 1 - a' 1| := by
  refine (quadrilateral_distance_bound_1 (L := 2 * R) (h.max_101 hR hc (by simp)) (h.max_101 hR hc (by simp)) (h.max_101 hR hc (by simp))
    (h.max_101 hR hc (by simp)) (normalized_value_mem_unit_interval hR (ha 0)) (normalized_value_mem_unit_interval hR (ha 1)) (normalized_value_mem_unit_interval hR (ha' 0))
    (normalized_value_mem_unit_interval hR (ha' 1))).trans_eq ?_
  rw [← normalized_sub_mul_two_radius hR (a 0), ← normalized_sub_mul_two_radius hR (a 1), abs_mul _ (2 * R), abs_mul _ (2 * R),
    abs_of_pos (show 0 < 2 * R by positivity)]

theorem bounded_embedding_set.bounded_lattice_coordinates {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)))
    {a : double_block_equiv} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (exists_scaled_comparison_maps G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq : EquilateralQuadrilateral G.toMonotoneTensorFunctional (2 * R) (ι (c false false)) (ι (c true false)) (ι (c true true)) (ι (c false true)) :=
    quadrilateral_distance_bound _ (h.max_101 hR hc (by simp)) (h.max_101 hR hc (by simp)) (h.max_101 hR hc (by simp))
      (h.max_101 hR hc (by simp)) (by rw [G.dist_comm_1 (ι (c false false))]; linarith)
  have mab_100 : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 *
      (((if i then 1 else 0) - exists_valuation_extension_adjoin R (pos p 0)) ^ 2 + ((if j then 1 else 0) - exists_valuation_extension_adjoin R (pos p 1)) ^ 2) := fun i j => by
    by_cases he : p = c (!i) (!j)
    · have diag : G.d (ι (c i j)) (ι (c (!i) (!j))) ^ 2 = 2 * (2 * R) ^ 2 := by
        cases i <;> cases j
        exacts [sq.ac, G.dist_comm_1 _ _ ▸ sq.norm_sq_mul_pow_le_sum_of_squares, sq.norm_sq_mul_pow_le_sum_of_squares, G.dist_comm_1 _ _ ▸ sq.ac]
      rw [he, diag, hc]
      cases i <;> cases j <;> simp [valuation_extension_self hR, fraction_field_image_neg] <;> linarith
    · rw [← corner_distance_formula hR hc]
      exact pow_le_pow_left₀ (G.degree_nonneg_of_frame _ _) (h.idempotent_glue_mul hR hc i j he) 2
  refine (sq_eq_sq₀ (G.degree_nonneg_of_frame _ _) dist_nonneg).1 ?_
  rw [dist_sq_eq_symm_integral hR]
  exact sq.square_corner_estimate ⟨by simpa using mab_100 false false, by simpa using mab_100 true false, by simpa using mab_100 true true,
    by simpa using mab_100 false true⟩ (normalized_value_mem_unit_interval hR (hp 0)) (normalized_value_mem_unit_interval hR (hp 1)) (normalized_value_mem_unit_interval hR (ha 0)) (normalized_value_mem_unit_interval hR (ha 1))

theorem bounded_embedding_set.bound {G : GeodesicTensorFunctional P} {ι : Λ → P} (h : bounded_embedding_set pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases he : p = c true true
  · have := G.dist_triangle_1 (ι (c false false)) (ι (c true false)) (ι (c true true))
    have h₁ := h.max_101 hR hc (i := false) (j := false) (i' := true) (j' := false) (by simp)
    have h₂ := h.max_101 hR hc (i := true) (j := false) (i' := true) (j' := true) (by simp)
    rw [he]
    linarith [dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.idempotent_glue_mul hR hc false false he]

theorem bounded_embedding_limit {P : ℕ → Type} (G : ∀ n, GeodesicTensorFunctional (P n)) (ι : ∀ n, Λ → P n) (h : ∀ n, bounded_embedding_set pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) + (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : double_block_equiv} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (exists_scaled_comparison_maps (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hsurj, h_loc_17783, hlim⟩ := exists_geodesic_ultralimit G (fun n => ι n (c false false)) (hyperfilter ℕ)
  choose ι' hι using fun p => hsurj (fun n => ι n p) ⟨_, fun n => (h n).bound hR hc p⟩
  have short : bounded_embedding_set pos c H ι' := fun p q hpq =>
    le_of_tendsto' (hlim _ _) fun n => by rw [hι, hι]; exact h n p q hpq
  have full : 4 * √2 * R - 0 ≤
      H.d (ι' (c true true)) (ι' (c false false)) + H.d (ι' (c true false)) (ι' (c false true)) :=
    le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim _ _).add (hlim _ _)) fun n => by simpa only [hι] using hd n
  rw [← short.bounded_lattice_coordinates hR hc (by linarith) ha hp]
  refine (hlim _ _).congr fun n => ?_
  simp only [exists_scaled_comparison_maps, four_point_interpolation, h_loc_17783 n _ _ _ (normalized_value_mem_unit_interval hR (ha 0)), h_loc_17783 n _ _ _ (normalized_value_mem_unit_interval hR (ha 1)), hι]

end

end RealBounds

end Ari_102
