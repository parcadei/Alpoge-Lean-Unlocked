module

public import P.BarycenterVarianceLe_M09709
import P.DistLeOfApproxMinimizers_M17783

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102.Had_100.FiniteApproximation
variable {X : Type*} [MetricSpace X] [Had_100 X]

theorem exists_isometry_invariant_center {S : Set X} (ne : S.Nonempty) {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) :
    ∃ c, (∀ s ∈ S, dist s c ≤ r) ∧ (∀ e : X ≃ᵢ X, e '' S = S → e c = c) ∧ ∀ K, NonemptyClosedConvexSet K → S ⊆ K → c ∈ K := by
  have : Nonempty X := ⟨x⟩
  have : Nonempty S := ne.to_subtype
  let f : X → ℝ := fun y => ⨆ s : S, dist (s : X) y ^ 2
  have hbdd : ∀ y, BddAbove (Set.range fun s : S => dist (s : X) y ^ 2) := fun y => ⟨(r + dist x y) ^ 2, by
    rintro _ ⟨s, rfl⟩
    exact pow_le_pow_left₀ dist_nonneg ((dist_triangle _ x y).trans (by linarith [h s s.2])) 2⟩
  have hle : ∀ y c, f y ≤ c ↔ ∀ s ∈ S, dist s y ^ 2 ≤ c := fun y c =>
    (ciSup_le_iff (hbdd y)).trans Subtype.forall
  have has_independent_restrictions : ∀ y, ∀ s ∈ S, dist s y ^ 2 ≤ f y := fun y => (hle y _).1 le_rfl
  have hconv : real_function_condition_1 f := fun y z t ht => (hle _ _).2 fun s hs => (dist_sq_geodesic_le y z s ht).trans (by
    linarith [mul_le_mul_of_nonneg_left (has_independent_restrictions y s hs) (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left (has_independent_restrictions z s hs) ht.1])
  have hl : ∀ c, IsClosed {y | f y ≤ c} := fun c => by
    simp only [hle, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  obtain ⟨s₀, hs₀⟩ := ne
  obtain ⟨c, -, hc⟩ := hconv.exists_integral_derivation_witness NonemptyClosedConvexSet.exists_etale_algebra_of_polynomials hl fun y => (sq_nonneg _).trans (has_independent_restrictions y s₀ hs₀)
  have huniq : ∀ y, f y ≤ f c → y = c := fun y hy =>
    (eq_of_dist_sq_nonpos (by linarith [hc y trivial])).symm
  refine ⟨c, fun s hs => ?_, fun e he => huniq _ ((hle _ _).2 fun s hs => ?_), fun K hK hSK => ?_⟩
  · have hx : f x ≤ r ^ 2 := (hle _ _).2 fun s hs => pow_le_pow_left₀ dist_nonneg (h s hs) 2
    refine (pow_le_pow_iff_left₀ dist_nonneg (dist_nonneg.trans (h s hs)) two_ne_zero).1 ?_
    linarith [has_independent_restrictions c s hs, hc x trivial, sq_nonneg (dist c x)]
  · rw [← he] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    rw [e.dist_eq]
    exact has_independent_restrictions c s' hs'
  · have hp : proj K c = c := huniq _ ((hle _ _).2 fun s hs => by
      have := (proj_mem_and_sub_mem hK c).2 s (hSK hs)
      rw [dist_comm c s, dist_comm (proj K c) s] at this
      linarith [has_independent_restrictions c s hs, sq_nonneg (dist c (proj K c))])
    rw [← hp]
    exact proj_mem hK c

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem exists_nearby_fixed_point {K : Set X} (hK : NonemptyClosedConvexSet K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  obtain ⟨c, hr, hfix, hmem⟩ := exists_isometry_invariant_center (S := MulAction.orbit G x) (MulAction.nonempty_orbit x) (x := x)
    (r := r) (by rintro _ ⟨g, rfl⟩; exact h g)
  refine ⟨c, hmem K hK (by rintro _ ⟨g, rfl⟩; exact hx g), fun g => ?_, ?_⟩
  · exact hfix (IsometryEquiv.constSMul g) (MulAction.smul_orbit g x)
  · rw [dist_comm]
    exact hr x (MulAction.mem_orbit_self x)

theorem exists_invariant_representative (x : X) (r : ℝ) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, -, hp⟩ := exists_nearby_fixed_point NonemptyClosedConvexSet.exists_etale_algebra_of_polynomials x r (fun _ => trivial) h
  exact ⟨p, hp⟩

theorem fixed_points_closed_convex (h : (MulAction.fixedPoints G X).Nonempty) : NonemptyClosedConvexSet (MulAction.fixedPoints G X) := by
  refine ⟨?_, fun x hx y hy t ht g => admissible_isometry_equalizer (isometry_smul X g) isometry_id x (hx g) y (hy g) t ht, h⟩
  have : MulAction.fixedPoints G X = ⋂ g : G, {x | g • x = x} := by
    ext x
    simp [MulAction.mem_fixedPoints]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem orbit_average_eq_projection [Nonempty X] [Fintype G] (y : X) :
    weighted_barycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h0 : ∀ g ∈ (Finset.univ : Finset G), (0:ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _g : G, (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard]
  set b := weighted_barycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) with hb
  have hfix : b ∈ MulAction.fixedPoints G X := fun g => by
    have hm := map_weighted_barycenter Finset.univ _ (fun k : G => k • y) h0 h1 (isometry_smul X g)
    have he := weighted_barycenter_reindex Finset.univ _ (fun k : G => k • y) h0 h1 Finset.univ (Equiv.mulLeft g) (by simp)
    simp only [Equiv.coe_mulLeft, mul_smul] at he
    exact hm.trans he
  have hF : NonemptyClosedConvexSet (MulAction.fixedPoints G X) := fixed_points_closed_convex ⟨b, hfix⟩
  have hsum : ∀ z ∈ MulAction.fixedPoints G X,
      ∑ g : G, (1 / Fintype.card G : ℝ) * dist z (g • y) ^ 2 = dist y z ^ 2 := fun z hz => by
    have hd : ∀ g : G, dist z (g • y) = dist y z := fun g => by
      conv_lhs => rw [← hz g]
      rw [dist_smul, dist_comm]
    simp only [hd]
    rw [← Finset.sum_mul, h1, one_mul]
  refine eq_proj_of_dist_le hF hfix ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_)
  rw [← hsum b hfix, ← hsum _ (proj_mem hF y)]
  exact weighted_barycenter_minimizes_energy Finset.univ _ (fun g : G => g • y) h0 h1 _

end Ari_102.Had_100.FiniteApproximation
