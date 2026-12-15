module

public import P.ExistsUniformWitnesses_M41636
public import P.ExistsBoundAfterMatrixMap_M03255
import P.PairPropertyOfSingleton_M78003

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

variable {D S C R : Type}

private theorem tendsto_iterated_filter {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ}
    {g : D → ℝ} {a : ℝ} (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m)))
    (hg : Tendsto g 𝒟 (𝓝 a)) : Tendsto f (iterated_finite_family_bound 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U ⟨ha, hU⟩ => eventually_product_iff.2 ?_
  filter_upwards [h, hg (hU.mem_nhds ha)] with m hm hgm
  exact hm (hU.mem_nhds hgm)

def ideal_height_bound_of_extension {𝒜 : S → Type} (u : C → ∀ σ, Moc_101 (𝒜 σ)) (c : C) (z : ℕ × S) : Moc_101 (𝒜 z.2) :=
  (u c z.2).eval_weighted_homogeneous_scale (1 / (z.1 + 1))

def transfer_filter_condition (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, Moc_101 (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).inv_product_pos_and_le_inv_mul_pow ≤ B

def local_transfer_compatibility (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, Moc_101 (𝒜 σ)) (t : R → ∀ σ, Moc_101 (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱,
    (exi_114 1 ((t k σ).eval_weighted_homogeneous_scale η) ((u c σ).eval_weighted_homogeneous_scale η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.finsupp_integer_weight_compatibility) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, Moc_101 (𝒜 σ)} {t : R → ∀ σ, Moc_101 (𝒜 σ)}

private theorem tendsto_mul_log_at_top : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) bounded_polynomial_field_transfer (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem transfer_filter_condition.adapted_family_of_lift (h : transfer_filter_condition (𝒱 : Filter S) u) :
    binary_lattice_criterion (A := fun z : ℕ × S => 𝒜 z.2) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S)) (ideal_height_bound_of_extension u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have h0 : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1)) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱) (𝓝 0) :=
    tendsto_iterated_filter (.of_forall fun _ => tendsto_const_nhds) tendsto_mul_log_at_top
  refine squeeze_zero' (.of_forall fun z => Moc_101.valuation_cover_nonneg _) ?_ (by simpa using h0.const_mul B)
  refine eventually_product_iff.2 (.of_forall fun m => hB.mono fun σ hσ => ?_)
  show ((u c σ).eval_weighted_homogeneous_scale (1 / ((m : ℝ) + 1))).inv_product_pos_and_le_inv_mul_pow ≤ B * ((m : ℝ) + 1)⁻¹
  rw [Moc_101.cover_scale_mul _ (by positivity), one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hσ (by positivity)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem transfer_filter_condition.exists_uniform_eventual_bound (h : transfer_filter_condition (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).inv_product_pos_and_le_inv_mul_pow ≤ B := by
  choose B hB using fun i => h (c i)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  exact ⟨M, eventually_all.2 fun i => (hB i).mono fun σ hσ => hσ.trans (hM i)⟩

private theorem local_transfer_compatibility.exists_uniform_eventual_bound (h : local_transfer_compatibility F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι]
    [Fintype κ] (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S),
      ∀ k i, (exi_114 1 ((t (r k) σ).eval_weighted_homogeneous_scale η) ((u (c i) σ).eval_weighted_homogeneous_scale η)).ex F 1 ≤ B := by
  choose B hB using fun p : κ × ι => h (c p.2) (r p.1)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  refine ⟨M, fun η hη => ?_⟩
  filter_upwards [eventually_all.2 fun p => hB p η hη] with σ hσ k i
  exact (hσ (k, i)).trans (hM (k, i))

section BoundedCurveFrames
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
  (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (FiniteMatrixSum.pair_property_of_singleton (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ)
    (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem eventually_uniformly_bounded_val (hu : transfer_filter_condition (𝒱 : Filter S) u) (ht : transfer_filter_condition (𝒱 : Filter S) t)
    (hb : local_transfer_compatibility F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨h_loc_7156, h_loc_7275⟩ := hu.exists_uniform_eventual_bound fun i => (a i).c
  obtain ⟨ArithmeticProjectorData, h_loc_7742⟩ := ht.exists_uniform_eventual_bound fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.exists_uniform_eventual_bound (fun i => (a i).c) fun k => (b k).c
  have hR := le_max_right 0 (max h_loc_7156 ArithmeticProjectorData)
  exact ⟨_, fun η hη => (h_loc_7275.and (h_loc_7742.and (hB η hη))).mono fun σ h =>
    FiniteMatrixSum.singleton_ex_upper_bound F _ _ _ _ m hη (le_max_left _ _)
      (fun k => (h.2.1 k).trans ((le_max_right _ _).trans hR))
      (fun i => (h.1 i).trans ((le_max_left _ _).trans hR)) h.2.2⟩

private theorem exists_iterated_limit_val (hu : transfer_filter_condition (𝒱 : Filter S) u) (ht : transfer_filter_condition (𝒱 : Filter S) t)
    (hb : local_transfer_compatibility F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧
        Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := eventually_uniformly_bounded_val b a m hu ht hb
  have h0 : ∀ η σ, 0 ≤ val F u t b a m η σ := fun _ _ => FiniteVariableFamily.ex_nonneg _ _ _
  have hG : ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (val F u t b a m η) 𝒱 (𝓝 (exists_pointwise_ultrafilter_limit 𝒱 (val F u t b a m η))) := fun η hη =>
    tendsto_ultrafilter_of_bounded_1 𝒱 ((hB η hη).mono fun σ h => abs_le.2 ⟨by linarith [h0 η σ], h⟩)
  have hc : ConvexOn ℝ (Set.Ioc 0 1) fun η => exists_pointwise_ultrafilter_limit 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p q hp hq hpq => ?_⟩
    obtain rfl : p = 1 - q := by linarith
    simp only [smul_eq_mul]
    refine le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hq hpq))
      (((hG x hx).const_mul _).add ((hG y hy).const_mul _)) fun σ => ?_
    exact FiniteMatrixSum.singleton_ex_convex_bound F _ _ _ _ m x y ⟨hq, by linarith⟩
  obtain ⟨L, hL⟩ := FiniteMatrixSum.exists_right_limit_of_bounded_monotone hc fun η hη =>
    ⟨ge_of_tendsto (hG η hη) (.of_forall (h0 η)), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem weighted_family_limit (hu : transfer_filter_condition (𝒱 : Filter S) u) (ht : transfer_filter_condition (𝒱 : Filter S) t)
    (hb : local_transfer_compatibility F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (homogeneous_zero_of_linear_tests s (fun k => (ideal_height_bound_of_extension t (b k).c z).up (-(s * (b k).h)))
        (fun i => (ideal_height_bound_of_extension u (a i).c z).up (s * (a i).h)) m).ex F s) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := exists_iterated_limit_val b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) bounded_polynomial_field_transfer (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using tendsto_mul_log_at_top.div_const s, .of_forall fun n => div_pos (by positivity) hs⟩
  refine tendsto_iterated_filter ?_ (hL.comp hη)
  filter_upwards [hη.eventually (Ioc_mem_nhdsGT one_pos)] with n hn
  refine (hG _ hn).congr fun σ => ?_
  exact (FiniteMatrixSum.singleton_ex_rescale F (fun k => t (b k).c σ) (fun k => (b k).h)
    (fun i => u (a i).c σ) (fun i => (a i).h) m hF hs (1 / (n + 1))).symm

end BoundedCurveFrames

include hF in
theorem exists_norm_scaling_transfer (hu : transfer_filter_condition (𝒱 : Filter S) u) (ht : transfer_filter_condition (𝒱 : Filter S) t)
    (hb : local_transfer_compatibility F (𝒱 : Filter S) u t) : ∃ r : FinitelyGeneratedRelAlgClosedBase C R, r.MatrixNormScaling ∧ ∀ s > (0 : ℝ),
      flat_valuation_transfer F (A := fun z : ℕ × S => 𝒜 z.2) (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱 : Filter (ℕ × S)) s (ideal_height_bound_of_extension u) (ideal_height_bound_of_extension t)
        r := by
  obtain ⟨r, hr, h_loc_20222⟩ := eventually_trace_bounded F (iterated_finite_family_bound bounded_polynomial_field_transfer 𝒱) one_pos (ideal_height_bound_of_extension u) (ideal_height_bound_of_extension t) hu.adapted_family_of_lift
    ht.adapted_family_of_lift fun c k => (hb c k).imp fun B hB => eventually_product_iff.2 (.of_forall fun n =>
      hB (1 / (n + 1)) ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩)
  refine ⟨r, h_loc_20222, fun s hs => ?_⟩
  intro ι κ _ _ b a m
  obtain ⟨L, hL⟩ := weighted_family_limit hF b a m hu ht hb
  rw [← tendsto_nhds_unique (hL 1 one_pos) (hr b a m)]
  exact hL s hs

end Ari_102.FiniteConfigurations
