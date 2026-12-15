module
public import P.DifferentialCoverTransform_M59972
public import P.BasisCoordinatesModLift_M39980
public import P.CardCarryPairsLe_M90643

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 PrimeLocalAnalysis
open Ari_102.PrimeLocalAnalysis.ResidueSums Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem map_eq_of_basis_coordinates_mod_eq {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ}
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) {t t' : O} (h : basis_coordinates_mod b q t = basis_coordinates_mod b q t') : ι t = ι t' := by
  have h1 : basis_coordinates_mod b q (t - t') = 0 := by
    have e := map_sub (coordinate_extension_add_hom b q) t t'
    simp only [coordinates_eq_basis_mod] at e
    rw [e, h, sub_self]
  rw [coordinates_mod_eq_zero_iff] at h1
  have h2 : t - t' ∈ RingHom.ker ι :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)) h1
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

private theorem generators_mem_ker_of_span_eq {K : Type} [CommRing K] {ι : O →+* K} {π : O} {s : ℕ}
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) : π ∈ RingHom.ker ι ∧ ((s : ℕ) : O) ∈ RingHom.ker ι := by
  rw [← hπ]
  exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private theorem cast_mem_ring_hom_ker {K : Type} [CommRing K] {ι : O →+* K} {s : ℕ} (hs : ((s : ℕ) : O) ∈ RingHom.ker ι)
    {N : ℕ} (hN : s ∣ N) : ((N : ℕ) : O) ∈ RingHom.ker ι := by
  obtain ⟨k, rfl⟩ := hN
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hs

private theorem coordinate_cast_congr {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {s : ℕ}
    (hs : ((s : ℕ) : O) ∈ RingHom.ker ι) {q q' : ℕ} {x : mem_of_coordinate_extension D q} {l : mem_of_coordinate_extension D q'}
    (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) : ι (exists_uniform_adjoint_residual_bound b x) = ι (exists_uniform_adjoint_residual_bound b l) := by
  apply map_eq_of_basis_coordinates_mod_eq ι b hs
  funext j
  simp only [basis_coordinates_mod, repr_lift_apply, Int.cast_natCast]
  exact hx j

private theorem map_basis_coordinates_mod {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (t : O) : ι (exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b q t)) = ι t :=
  map_eq_of_basis_coordinates_mod_eq ι b hq (basis_coordinates_mod_lift_1 b _)

private theorem map_translate_coordinates {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (x : mem_of_coordinate_extension D q) (t : O) : ι (exists_uniform_adjoint_residual_bound b (translate_coordinates b x t)) = ι (exists_uniform_adjoint_residual_bound b x) + ι t := by
  rw [← map_add]
  apply map_eq_of_basis_coordinates_mod_eq ι b hq
  rw [basis_coordinates_mod_lift_1, basis_coordinates_mod_add, basis_coordinates_mod_lift_1]
  rfl

def transport_residue_coordinate (b : Module.Basis D ℤ O) (π : O) (s N : ℕ) {N₁ ρ M : ℕ} (x : mem_of_coordinate_extension D N₁) (r : mem_of_coordinate_extension D ρ)
    (z : mem_of_coordinate_extension D M) : mem_of_coordinate_extension D N :=
  basis_coordinates_mod b N (exists_uniform_adjoint_residual_bound b (translate_coordinates b x (π * exists_uniform_adjoint_residual_bound b r)) + (s : O) * exists_uniform_adjoint_residual_bound b z)

theorem coordinate_lift_of_dvd {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O} {s N N₁ ρ M : ℕ}
    [NeZero N] [NeZero N₁] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_arg_13166 : s ∣ N₁) {x : mem_of_coordinate_extension D N₁}
    {l : mem_of_coordinate_extension D N} (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) (r : mem_of_coordinate_extension D ρ)
    (z : mem_of_coordinate_extension D M) : ι (exists_uniform_adjoint_residual_bound b (transport_residue_coordinate b π s N x r z)) = ι (exists_uniform_adjoint_residual_bound b l) := by
  obtain ⟨h_ne_zero_475, hsk⟩ := generators_mem_ker_of_span_eq hπ
  have h_loc_15795 := cast_mem_ring_hom_ker hsk (show s ∣ N from ⟨M, hNM⟩)
  have h_loc_24343 := cast_mem_ring_hom_ker hsk h_arg_13166
  unfold transport_residue_coordinate
  rw [map_basis_coordinates_mod ι b h_loc_15795, map_add, map_mul, RingHom.mem_ker.mp hsk, zero_mul, add_zero,
    map_translate_coordinates ι b h_loc_24343, map_mul, RingHom.mem_ker.mp h_ne_zero_475, zero_mul, add_zero]
  exact coordinate_cast_congr ι b hsk hx

theorem residue_lift_of_span_ker {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_arg_13166 : s ∣ N₁) (h_lt_60 : s ∣ ρ)
    {L : characteristic_locus → mem_of_coordinate_extension D N} (hL : siegel_uniformization_1 L) {X₁ : characteristic_locus → mem_of_coordinate_extension D N₁}
    (hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod s) = (((L ω j).val : ℕ) : ZMod s))
    {R : characteristic_locus → mem_of_coordinate_extension D ρ} {Z' : characteristic_locus → mem_of_coordinate_extension D M} (h_loc_19010 : siegel_uniformization_1 fun ω => (R ω, Z' ω)) {Δ : Type} {W : characteristic_locus → Δ}
    (hW : Loc W) (hi : Indep (fun ω => (R ω, Z' ω)) (fun ω => (W ω, L ω, X₁ ω)))
    (h_loc_14366 : Indep (fun ω => ι (exists_uniform_adjoint_residual_bound b (L ω))) W) :
    siegel_uniformization_1 (fun ω => transport_residue_coordinate b π s N (X₁ ω) (R ω) (Z' ω)) ∧
      Indep (fun ω => transport_residue_coordinate b π s N (X₁ ω) (R ω) (Z' ω)) W := by
  classical
  obtain ⟨h_ne_zero_475, hsk⟩ := generators_mem_ker_of_span_eq hπ
  have h_loc_15795 := cast_mem_ring_hom_ker hsk (show s ∣ N from ⟨M, hNM⟩)
  obtain ⟨K₀, hK₀⟩ := IdealResidues.basis_residue_kernel_bound ι b hπ hNM h_arg_13166 h_lt_60 (D := D)
  have hK : ∀ (x : mem_of_coordinate_extension D N₁) (c : mem_of_coordinate_extension D N),
      (Finset.univ.filter fun e : mem_of_coordinate_extension D ρ × mem_of_coordinate_extension D M => transport_residue_coordinate b π s N x e.1 e.2 = c).card =
        if ι (exists_uniform_adjoint_residual_bound b c) = ι (exists_uniform_adjoint_residual_bound b x) then K₀ else 0 := fun x c => hK₀ x c
  have hX₁ : Loc X₁ := hi.2.1.comp (fun p : Δ × mem_of_coordinate_extension D N × mem_of_coordinate_extension D N₁ => p.2.2)
  have h_le_3843 : ∀ ω, ι (exists_uniform_adjoint_residual_bound b (X₁ ω)) = ι (exists_uniform_adjoint_residual_bound b (L ω)) := fun ω => coordinate_cast_congr ι b hsk (hX ω)
  have key : ∀ (c : mem_of_coordinate_extension D N) (w : Δ),
      thi_100 (fun ω => transport_residue_coordinate b π s N (X₁ ω) (R ω) (Z' ω) = c ∧ W ω = w) =
        (K₀ : ℝ) / Fintype.card (mem_of_coordinate_extension D ρ × mem_of_coordinate_extension D M) * thi_100 (fun ω => ι (exists_uniform_adjoint_residual_bound b (L ω)) = ι (exists_uniform_adjoint_residual_bound b c)) *
          thi_100 (fun ω => W ω = w) := by
    intro c w
    have e1 := expectation_eq_average_constant h_loc_19010 hi (fun (dou_100 : Δ × mem_of_coordinate_extension D N × mem_of_coordinate_extension D N₁) (e : mem_of_coordinate_extension D ρ × mem_of_coordinate_extension D M) =>
      transport_residue_coordinate b π s N dou_100.2.2 e.1 e.2 = c ∧ dou_100.1 = w)
    simp only at e1
    rw [e1, Fintype.expect_eq_sum_div_card]
    have e2 : ∀ e : mem_of_coordinate_extension D ρ × mem_of_coordinate_extension D M, thi_100 (fun ω => transport_residue_coordinate b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w) =
        ∑ x : mem_of_coordinate_extension D N₁, if transport_residue_coordinate b π s N x e.1 e.2 = c then thi_100 (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro e
      have hA : Loc fun ω => transport_residue_coordinate b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w :=
        (hX₁.exi_114 hW).comp (fun p => transport_residue_coordinate b π s N p.1 e.1 e.2 = c ∧ p.2 = w)
      rw [sum_over_fibers_2 hA hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · exact FiniteMeasureModels.frame_matrix_congr fun ω => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rw [h.2]; exact hx, h.1⟩, h.2⟩⟩
      · exact measure_eq_zero_of_forall_not fun ω h => hx (by rw [← h.2]; exact h.1.1)
    simp_rw [e2]
    rw [Finset.sum_comm]
    have spe_100 : ∀ x : mem_of_coordinate_extension D N₁, (∑ e : mem_of_coordinate_extension D ρ × mem_of_coordinate_extension D M,
        if transport_residue_coordinate b π s N x e.1 e.2 = c then thi_100 (fun ω => W ω = w ∧ X₁ ω = x) else 0) =
          if ι (exists_uniform_adjoint_residual_bound b c) = ι (exists_uniform_adjoint_residual_bound b x) then (K₀ : ℝ) * thi_100 (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro x
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hK x c]
      split_ifs <;> simp
    simp_rw [spe_100]
    have hA' : Loc fun ω => ι (exists_uniform_adjoint_residual_bound b (L ω)) = ι (exists_uniform_adjoint_residual_bound b c) ∧ W ω = w :=
      (hL.1.exi_114 hW).comp (fun p => ι (exists_uniform_adjoint_residual_bound b p.1) = ι (exists_uniform_adjoint_residual_bound b c) ∧ p.2 = w)
    have finite_prime_condition_of_max_valuation_diff : (∑ x : mem_of_coordinate_extension D N₁, if ι (exists_uniform_adjoint_residual_bound b c) = ι (exists_uniform_adjoint_residual_bound b x) then (K₀ : ℝ) * thi_100 (fun ω => W ω = w ∧ X₁ ω = x)
        else 0) = K₀ * thi_100 (fun ω => ι (exists_uniform_adjoint_residual_bound b (L ω)) = ι (exists_uniform_adjoint_residual_bound b c) ∧ W ω = w) := by
      rw [sum_over_fibers_2 hA' hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · congr 1
        refine FiniteMeasureModels.frame_matrix_congr fun ω => ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rw [← h_le_3843 ω, h.2]
        exact hx.symm
      · have h0 : thi_100 (fun ω => (ι (exists_uniform_adjoint_residual_bound b (L ω)) = ι (exists_uniform_adjoint_residual_bound b c) ∧ W ω = w) ∧ X₁ ω = x) = 0 :=
          measure_eq_zero_of_forall_not fun ω h => hx (by rw [← h.2, h_le_3843 ω]; exact h.1.1.symm)
        rw [h0, mul_zero]
    rw [finite_prime_condition_of_max_valuation_diff]
    have integral_polynomial_hypothesis_of_aux_conditions := independent_event_factorization h_loc_14366 (fun k => k = ι (exists_uniform_adjoint_residual_bound b c)) w
    rw [integral_polynomial_hypothesis_of_aux_conditions]
    ring
  have h_loc_20694 : Loc fun ω => transport_residue_coordinate b π s N (X₁ ω) (R ω) (Z' ω) :=
    (hX₁.exi_114 h_loc_19010.1).comp (fun p => transport_residue_coordinate b π s N p.1 p.2.1 p.2.2)
  obtain ⟨sigma_mem_subring, h_ne_zero_245⟩ := analytic_interpolation_of_height_bound hW
  have analytic_exp_bound : ∀ c : mem_of_coordinate_extension D N, thi_100 (fun ω => transport_residue_coordinate b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      (K₀ : ℝ) / Fintype.card (mem_of_coordinate_extension D ρ × mem_of_coordinate_extension D M) * thi_100 (fun ω => ι (exists_uniform_adjoint_residual_bound b (L ω)) = ι (exists_uniform_adjoint_residual_bound b c)) := by
    intro c
    have hA : Loc fun ω => transport_residue_coordinate b π s N (X₁ ω) (R ω) (Z' ω) = c := h_loc_20694.comp (fun d => d = c)
    rw [sum_over_fibers_2 hA hW h_ne_zero_245]
    simp_rw [key]
    rw [← Finset.mul_sum, sum_fiber_measures_eq_one hW h_ne_zero_245, mul_one]
  have log_height_add_le_of_finrank_le : ∀ a a' : mem_of_coordinate_extension D N, ι (exists_uniform_adjoint_residual_bound b (a + a')) = ι (exists_uniform_adjoint_residual_bound b a) + ι (exists_uniform_adjoint_residual_bound b a') := by
    intro a a'
    rw [← map_add]
    apply map_eq_of_basis_coordinates_mod_eq ι b h_loc_15795
    rw [basis_coordinates_mod_lift_1, basis_coordinates_mod_add, basis_coordinates_mod_lift_1, basis_coordinates_mod_lift_1]
  have h0 : ι (exists_uniform_adjoint_residual_bound b (0 : mem_of_coordinate_extension D N)) = 0 := by
    have := log_height_add_le_of_finrank_le 0 0
    rw [add_zero] at this
    linear_combination -this
  have fib : ∀ c : mem_of_coordinate_extension D N, (Finset.univ.filter fun l : mem_of_coordinate_extension D N => ι (exists_uniform_adjoint_residual_bound b l) = ι (exists_uniform_adjoint_residual_bound b c)).card =
      (Finset.univ.filter fun l : mem_of_coordinate_extension D N => ι (exists_uniform_adjoint_residual_bound b l) = ι (exists_uniform_adjoint_residual_bound b (0 : mem_of_coordinate_extension D N))).card := by
    intro c
    refine Finset.card_bij' (fun l _ => l - c) (fun l _ => l + c) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have := log_height_add_le_of_finrank_le (l - c) c
      rw [sub_add_cancel] at this
      linear_combination hl - this - h0
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      linear_combination log_height_add_le_of_finrank_le l c + hl + h0
    · intro l _
      exact sub_add_cancel l c
    · intro l _
      exact add_sub_cancel_right l c
  have hpr : ∀ c : mem_of_coordinate_extension D N, thi_100 (fun ω => ι (exists_uniform_adjoint_residual_bound b (L ω)) = ι (exists_uniform_adjoint_residual_bound b c)) =
      thi_100 (fun ω => ι (exists_uniform_adjoint_residual_bound b (L ω)) = ι (exists_uniform_adjoint_residual_bound b (0 : mem_of_coordinate_extension D N))) := by
    intro c
    have ha := frame_predicate_rename hL.1 (fun l => ι (exists_uniform_adjoint_residual_bound b l) = ι (exists_uniform_adjoint_residual_bound b c)) (s := Finset.univ) (fun _ => Finset.mem_univ _)
    have hb := frame_predicate_rename hL.1 (fun l => ι (exists_uniform_adjoint_residual_bound b l) = ι (exists_uniform_adjoint_residual_bound b (0 : mem_of_coordinate_extension D N))) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [ha, hb]
    simp_rw [hL.2]
    rw [Finset.sum_const, Finset.sum_const, fib c]
  have hκ : ∀ c : mem_of_coordinate_extension D N, thi_100 (fun ω => transport_residue_coordinate b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      1 / Fintype.card (mem_of_coordinate_extension D N) := by
    have szp_100 : ∀ c : mem_of_coordinate_extension D N, thi_100 (fun ω => transport_residue_coordinate b π s N (X₁ ω) (R ω) (Z' ω) = c) =
        thi_100 (fun ω => transport_residue_coordinate b π s N (X₁ ω) (R ω) (Z' ω) = 0) := fun c => by rw [analytic_exp_bound, analytic_exp_bound, hpr c]
    have hsum := sum_fiber_measures_eq_one h_loc_20694 (s := Finset.univ) (fun _ => Finset.mem_univ _)
    simp_rw [szp_100] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    intro c
    rw [szp_100 c]
    have hpos : (0 : ℝ) < Fintype.card (mem_of_coordinate_extension D N) := by exact_mod_cast Fintype.card_pos
    field_simp
    linarith
  refine ⟨⟨h_loc_20694, hκ⟩, h_loc_20694, hW, fun c w => ?_⟩
  rw [key, analytic_exp_bound]

theorem coordinate_interpolation_bound (b : Module.Basis D ℤ O) (π : O) {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (h_arg_13166 : s ∣ N₁) {X₁ : characteristic_locus → mem_of_coordinate_extension D N₁} {R : characteristic_locus → mem_of_coordinate_extension D ρ} {Z' : characteristic_locus → mem_of_coordinate_extension D M}
    (int_109 : siegel_uniformization_1 Z') (hi : Indep Z' fun ω => (X₁ ω, R ω)) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (transport_residue_coordinate b π s N (X₁ ω) (R ω) (Z' ω)) ≠
      exists_uniform_adjoint_residual_bound b (translate_coordinates b (X₁ ω) (π * exists_uniform_adjoint_residual_bound b (R ω))) + (s : O) * exists_uniform_adjoint_residual_bound b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N :=
  IdealResidues.uniform_independent_coordinate_extension b hNM h_arg_13166 int_109
    (indep_of_observable_relation hi fun ω ω' h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2])

end com_125.Field
