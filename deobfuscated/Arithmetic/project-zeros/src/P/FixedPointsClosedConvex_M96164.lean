module

public import P.BarycenterVarianceLe_M09709
import P.DistLeOfApproxMinimizers_M17783

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102.Had_100.FiniteApproximation
variable {X : Type*} [MetricSpace X] [Had_100 X]

private theorem bdd_above_range_dist_sq {S : Set X} {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) (y : X) :
    BddAbove (Set.range fun s : S => dist (s : X) y ^ 2) := by
  refine ⟨(r + dist x y) ^ 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact pow_le_pow_left₀ dist_nonneg (by linarith [dist_triangle (s : X) x y, h s s.2]) 2

theorem exists_isometry_invariant_center {S : Set X} (ne : S.Nonempty) {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) :
    ∃ c, (∀ s ∈ S, dist s c ≤ r) ∧ (∀ e : X ≃ᵢ X, e '' S = S → e c = c) ∧
      ∀ K, NonemptyClosedConvexSet K → S ⊆ K → c ∈ K := by
  obtain ⟨x0, hx0⟩ := ne
  have : Nonempty X := ⟨x⟩
  have : Nonempty S := ⟨⟨x0, hx0⟩⟩
  set f : X → ℝ := fun y => ⨆ s : S, dist (s : X) y ^ 2
  have up_le_1 : ∀ y, ∀ s ∈ S, dist s y ^ 2 ≤ f y := fun y s hs => le_ciSup (bdd_above_range_dist_sq h y) ⟨s, hs⟩
  have valuation_eval_le_one : ∀ y a, (∀ s ∈ S, dist s y ^ 2 ≤ a) → f y ≤ a := fun y a ha =>
    ciSup_le fun s => ha s s.2
  have sc : real_function_condition_1 f := fun y z t ht => valuation_eval_le_one _ _ fun s hs => by
    nlinarith [dist_sq_geodesic_le y z s ht, up_le_1 y s hs, up_le_1 z s hs, ht.1, ht.2]
  have cl : ∀ a, IsClosed {y | f y ≤ a} := fun a => by
    simp only [f, fun y => ciSup_le_iff (a := a) (bdd_above_range_dist_sq h y), Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const
  have pair_eq_code_of_equality : ∀ y, 0 ≤ f y := fun y => Real.iSup_nonneg fun s => sq_nonneg _
  obtain ⟨c, -, hc⟩ := real_function_condition_1.exists_integral_derivation_witness NonemptyClosedConvexSet.exists_etale_algebra_of_polynomials sc cl pair_eq_code_of_equality
  have h_le_1852 : ∀ y, f y ≤ f c → c = y := fun y hy =>
    eq_of_dist_sq_nonpos (by linarith [hc y trivial])
  refine ⟨c, fun s hs => ?_, fun e he => (h_le_1852 _ (valuation_eval_le_one _ _ fun s hs => ?_)).symm,
    fun K hK hSK => ?_⟩
  · have hx : f x ≤ r ^ 2 := valuation_eval_le_one x _ fun s hs => pow_le_pow_left₀ dist_nonneg (h s hs) 2
    nlinarith [up_le_1 c s hs, hc x trivial, sq_nonneg (dist c x), dist_nonneg (x := s) (y := c),
      dist_nonneg.trans (h x0 hx0)]
  · obtain ⟨s', hs', rfl⟩ : s ∈ e '' S := by rwa [he]
    simpa [e.dist_eq] using up_le_1 c s' hs'
  · obtain ⟨hp, h_loc_21698⟩ := proj_mem_and_sub_mem hK c
    refine h_le_1852 _ (valuation_eval_le_one _ _ fun s hs => ?_) ▸ hp
    have := up_le_1 c s hs
    rw [dist_comm] at this ⊢
    linarith [h_loc_21698 s (hSK hs), sq_nonneg (dist c (proj K c))]

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem exists_nearby_fixed_point {K : Set X} (hK : NonemptyClosedConvexSet K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  obtain ⟨c, hd, hfix, hc⟩ := exists_isometry_invariant_center (S := Set.range fun g : G => g • x)
    ⟨x, 1, one_smul G x⟩ (x := x) (r := r) (by rintro _ ⟨g, rfl⟩; exact h g)
  refine ⟨c, hc K hK (by rintro _ ⟨g, rfl⟩; exact hx g),
    fun g => hfix (IsometryEquiv.constSMul g) ?_, ?_⟩
  · exact MulAction.smul_orbit g x
  · simpa [dist_comm] using hd x ⟨1, one_smul G x⟩

theorem exists_invariant_representative (x : X) (r : ℝ) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, -, hp, hd⟩ := exists_nearby_fixed_point (G := G) NonemptyClosedConvexSet.exists_etale_algebra_of_polynomials x r (fun _ => trivial) h
  exact ⟨p, hp, hd⟩

theorem fixed_points_closed_convex (h : (MulAction.fixedPoints G X).Nonempty) :
    NonemptyClosedConvexSet (MulAction.fixedPoints G X) where
  closed := by
    simp only [MulAction.fixedPoints, Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  convex x hx y hy t ht := MulAction.mem_fixedPoints.mpr fun g => by
    rw [stable_subset_smul g x y ht, MulAction.mem_fixedPoints.mp hx g, MulAction.mem_fixedPoints.mp hy g]
  ne := h

theorem orbit_average_eq_projection [Nonempty X] [Fintype G] (y : X) :
    weighted_barycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ (1 / Fintype.card G : ℝ) :=
    fun _ _ => by positivity
  have h1 : ∑ _g : G, (1 / Fintype.card G : ℝ) = 1 := by simp [hn]
  have hm := weighted_barycenter_minimizes_energy Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) h0 h1
    (proj (MulAction.fixedPoints G X) y)
  set b := weighted_barycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
  have hfix : b ∈ MulAction.fixedPoints G X := MulAction.mem_fixedPoints.mpr fun g => by
    have he := weighted_barycenter_reindex Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
      h0 h1 Finset.univ (Equiv.mulLeft g) (by simp)
    simp only [Equiv.coe_mulLeft, mul_smul] at he
    exact (map_weighted_barycenter Finset.univ _ (fun g => g • y) h0 h1 (isometry_smul X g)).trans he
  have hF := fixed_points_closed_convex ⟨b, hfix⟩
  have avg : ∀ p ∈ MulAction.fixedPoints G X,
      ∑ g : G, (1 / Fintype.card G : ℝ) * dist p (g • y) ^ 2 = dist p y ^ 2 := fun p hp => by
    have hg : ∀ g : G, dist p (g • y) = dist p y := fun g => by
      rw [← dist_smul g p y, MulAction.mem_fixedPoints.mp hp g]
    simp [hg, hn]
  rw [avg b hfix, avg _ (proj_mem hF y)] at hm
  refine eq_proj_of_dist_le hF hfix ?_
  rw [dist_comm y b, dist_comm y]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp hm

end Ari_102.Had_100.FiniteApproximation
