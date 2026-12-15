module
public import P.BasisCoordinatesMod_M45971

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.IdealResidues
open Ari_102 PrimeLocalAnalysis com_125.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace IdealQuotientRing

theorem repr_lift_apply (b : Module.Basis D ℤ O) {q : ℕ} (y : mem_of_coordinate_extension D q) (j : D) :
    b.repr (exists_uniform_adjoint_residual_bound b y) j = ((y j).val : ℤ) := by
  unfold exists_uniform_adjoint_residual_bound
  rw [b.repr_sum_self]

theorem repr_nat_cast_mul (b : Module.Basis D ℤ O) (q : ℕ) (t : O) (j : D) :
    b.repr ((q : O) * t) j = (q : ℤ) * b.repr t j := by
  have h : (q : O) * t = (q : ℤ) • t := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [h, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem basis_coordinates_mod_add (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    basis_coordinates_mod b q (t + t') = basis_coordinates_mod b q t + basis_coordinates_mod b q t' := by
  funext j; simp [basis_coordinates_mod]

theorem basis_coordinates_mod_sub (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    basis_coordinates_mod b q (t - t') = basis_coordinates_mod b q t - basis_coordinates_mod b q t' := by
  funext j; simp [basis_coordinates_mod]

theorem basis_coordinates_mod_mul (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : basis_coordinates_mod b q ((q : O) * t) = 0 := by
  funext j; simp [basis_coordinates_mod, repr_nat_cast_mul]

theorem coordinates_mod_eq_zero_iff (b : Module.Basis D ℤ O) (q : ℕ) (t : O) :
    basis_coordinates_mod b q t = 0 ↔ ∃ e : O, t = (q : O) * e := by
  constructor
  · intro h
    have hd : ∀ j, (q : ℤ) ∣ b.repr t j := fun j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa [basis_coordinates_mod] using congrFun h j)
    refine ⟨∑ j, (b.repr t j / q) • b j, ?_⟩
    apply b.repr.injective
    ext j
    rw [repr_nat_cast_mul, b.repr_sum_self, Int.mul_ediv_cancel' (hd j)]
  · rintro ⟨e, rfl⟩
    exact basis_coordinates_mod_mul b q e

theorem basis_coordinates_mod_eq_iff (b : Module.Basis D ℤ O) (q : ℕ) (t t' : O) :
    basis_coordinates_mod b q t = basis_coordinates_mod b q t' ↔ ∃ e : O, t - t' = (q : O) * e := by
  rw [← coordinates_mod_eq_zero_iff b q (t - t'), basis_coordinates_mod_sub, sub_eq_zero]

theorem basis_coordinates_mod_mul_congr (b : Module.Basis D ℤ O) {q : ℕ} (π : O) {t t' : O}
    (h : basis_coordinates_mod b q t = basis_coordinates_mod b q t') : basis_coordinates_mod b q (π * t) = basis_coordinates_mod b q (π * t') := by
  obtain ⟨e, he⟩ := (basis_coordinates_mod_eq_iff b q t t').1 h
  rw [basis_coordinates_mod_eq_iff]
  exact ⟨π * e, by rw [← mul_sub, he]; ring⟩

theorem basis_coordinates_mod_lift_1 (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (y : mem_of_coordinate_extension D q) :
    basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b y) = fun j => ZMod.castHom h (ZMod s) (y j) := by
  funext j
  show ((b.repr (exists_uniform_adjoint_residual_bound b y) j : ℤ) : ZMod s) = _
  rw [repr_lift_apply, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]

theorem coordinates_translate_mod (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (x : mem_of_coordinate_extension D q) (t : O) :
    basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b (translate_coordinates b x t)) = basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b x + t) := by
  rw [basis_coordinates_mod_lift_1 b h, basis_coordinates_mod_add, basis_coordinates_mod_lift_1 b h]
  funext j
  simp only [translate_coordinates, basis_coordinates_mod, Pi.add_apply, map_add, map_intCast]

theorem coordinates_sub_mod (b : Module.Basis D ℤ O) {q s : ℕ} [NeZero q] (h : s ∣ q) (r : mem_of_coordinate_extension D q) (a : O) :
    basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b (r - basis_coordinates_mod b q a)) = basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b r - a) := by
  rw [basis_coordinates_mod_lift_1 b h, basis_coordinates_mod_sub, basis_coordinates_mod_lift_1 b h]
  funext j
  simp only [basis_coordinates_mod, Pi.sub_apply, map_sub, map_intCast]

theorem card_affine_coordinate_fiber (b : Module.Basis D ℤ O) {s M N : ℕ} [NeZero N] [NeZero M]
    (hNM : N = s * M) (u : O) (c : mem_of_coordinate_extension D N) :
    (Finset.univ.filter fun z : mem_of_coordinate_extension D M => basis_coordinates_mod b N (u + (s : O) * exists_uniform_adjoint_residual_bound b z) = c).card =
      if basis_coordinates_mod b s u = basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b c) then 1 else 0 := by
  have hs : (s : ℤ) ≠ 0 := by
    intro h0
    apply NeZero.ne N
    rw [hNM, show s = 0 by exact_mod_cast h0, zero_mul]
  have h_loc_25007 : (N : ℤ) = s * M := by rw [hNM]; push_cast; ring
  have key : ∀ z : mem_of_coordinate_extension D M, basis_coordinates_mod b N (u + (s : O) * exists_uniform_adjoint_residual_bound b z) = c ↔
      ∀ j, (N : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := by
    intro z
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp [basis_coordinates_mod, repr_nat_cast_mul, repr_lift_apply, map_add]
  have h_loc_5166 : basis_coordinates_mod b s u = basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b c) ↔ ∀ j, (s : ℤ) ∣ ((c j).val : ℤ) - b.repr u j := by
    rw [funext_iff]
    refine forall_congr' fun j => ?_
    simp only [basis_coordinates_mod, repr_lift_apply]
    exact ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _
  have inj : ∀ z z' : mem_of_coordinate_extension D M, basis_coordinates_mod b N (u + (s : O) * exists_uniform_adjoint_residual_bound b z) = c →
      basis_coordinates_mod b N (u + (s : O) * exists_uniform_adjoint_residual_bound b z') = c → z = z' := by
    intro z z' hz hz'
    rw [key] at hz hz'
    funext j
    have h1 := dvd_sub (hz' j) (hz j)
    have e : (s : ℤ) * (((z j).val : ℤ) - (z' j).val) =
        (((c j).val : ℤ) - (b.repr u j + s * (z' j).val)) -
          (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) := by ring
    have h2 : (s : ℤ) * M ∣ s * (((z j).val : ℤ) - (z' j).val) := by rw [← h_loc_25007, e]; exact h1
    have h3 := Int.dvd_of_mul_dvd_mul_left hs h2
    have h4 : (((z' j).val : ℤ) : ZMod M) = (((z j).val : ℤ) : ZMod M) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 h3
    simpa using h4.symm
  split_ifs with hc
  · have hd := h_loc_5166.1 hc
    obtain ⟨k, hk⟩ : ∃ k : D → ℤ, ∀ j, (s : ℤ) * k j = ((c j).val : ℤ) - b.repr u j :=
      ⟨fun j => (((c j).val : ℤ) - b.repr u j) / s, fun j => Int.mul_ediv_cancel' (hd j)⟩
    have h0 : basis_coordinates_mod b N (u + (s : O) * exists_uniform_adjoint_residual_bound b (fun j => (k j : ZMod M))) = c := by
      rw [key]
      intro j
      have hm : (M : ℤ) ∣ k j - (((k j : ZMod M)).val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp
      have e : ((c j).val : ℤ) - (b.repr u j + s * ((k j : ZMod M).val : ℤ)) =
          s * (k j - ((k j : ZMod M).val : ℤ)) := by rw [mul_sub, hk]; ring
      rw [h_loc_25007, e]
      exact mul_dvd_mul_left _ hm
    rw [Finset.card_eq_one]
    refine ⟨fun j => (k j : ZMod M), ?_⟩
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hz => inj _ _ hz h0, fun hz => hz ▸ h0⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    apply hc
    rw [h_loc_5166]
    intro j
    have h1 := (key z).1 hz j
    have h2 : (s : ℤ) ∣ ((c j).val : ℤ) - (b.repr u j + s * (z j).val) := dvd_trans ⟨M, h_loc_25007⟩ h1
    have e : ((c j).val : ℤ) - b.repr u j =
        (((c j).val : ℤ) - (b.repr u j + s * (z j).val)) + s * (z j).val := by ring
    rw [e]
    exact dvd_add h2 (dvd_mul_right _ _)

open Classical in
theorem card_reduction_fiber {K : Type} [CommRing K] (b : Module.Basis D ℤ O) (ι : O →+* K) {π : O}
    {s ρ : ℕ} [NeZero ρ] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (h_lt_60 : s ∣ ρ) (w : O) :
    (Finset.univ.filter fun r : mem_of_coordinate_extension D ρ => basis_coordinates_mod b s (π * exists_uniform_adjoint_residual_bound b r) = basis_coordinates_mod b s w).card =
      if ι w = 0 then (Finset.univ.filter fun r : mem_of_coordinate_extension D ρ => basis_coordinates_mod b s (π * exists_uniform_adjoint_residual_bound b r) = 0).card
      else 0 := by
  split_ifs with hw
  · have hmem : w ∈ Ideal.span {π, (s : O)} := by rw [hπ]; exact hw
    obtain ⟨a, e, hae⟩ := Ideal.mem_span_pair.1 hmem
    have hwa : basis_coordinates_mod b s w = basis_coordinates_mod b s (π * a) := by
      rw [← hae, basis_coordinates_mod_add, mul_comm e, basis_coordinates_mod_mul,     add_zero, mul_comm a π]
    refine Finset.card_equiv (Equiv.subRight (basis_coordinates_mod b ρ a)) fun r => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
    rw [basis_coordinates_mod_mul_congr b π (coordinates_sub_mod b h_lt_60 r a),       mul_sub, basis_coordinates_mod_sub, sub_eq_zero, hwa]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    apply hw
    obtain ⟨f, hf⟩ := (basis_coordinates_mod_eq_iff b s _ _).1 hr.symm
    have hmem : w ∈ Ideal.span {π, (s : O)} :=
      Ideal.mem_span_pair.2 ⟨exists_uniform_adjoint_residual_bound b r, f, by linear_combination -hf⟩
    rw [hπ] at hmem
    exact (RingHom.mem_ker).1 hmem

end IdealQuotientRing

open IdealQuotientRing

open Classical in
theorem basis_residue_kernel_bound {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_arg_13166 : s ∣ N₁) (h_lt_60 : s ∣ ρ) :
    ∃ K₀ : ℕ, ∀ (x : mem_of_coordinate_extension D N₁) (c : mem_of_coordinate_extension D N),
      (Finset.univ.filter fun sum_mul_vec_smul : mem_of_coordinate_extension D ρ × mem_of_coordinate_extension D M =>
        basis_coordinates_mod b N (exists_uniform_adjoint_residual_bound b (translate_coordinates b x (π * exists_uniform_adjoint_residual_bound b sum_mul_vec_smul.1)) + (s : O) * exists_uniform_adjoint_residual_bound b sum_mul_vec_smul.2) = c).card =
        if ι (exists_uniform_adjoint_residual_bound b c) = ι (exists_uniform_adjoint_residual_bound b x) then K₀ else 0 := by
  refine ⟨(Finset.univ.filter fun r : mem_of_coordinate_extension D ρ => basis_coordinates_mod b s (π * exists_uniform_adjoint_residual_bound b r) = 0).card, fun x c => ?_⟩
  have e1 : ∀ r : mem_of_coordinate_extension D ρ,
      (∑ z : mem_of_coordinate_extension D M, if basis_coordinates_mod b N (exists_uniform_adjoint_residual_bound b (translate_coordinates b x (π * exists_uniform_adjoint_residual_bound b r)) + (s : O) * exists_uniform_adjoint_residual_bound b z) = c then 1 else 0) =
        if basis_coordinates_mod b s (π * exists_uniform_adjoint_residual_bound b r) = basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b c - exists_uniform_adjoint_residual_bound b x) then 1 else 0 := by
    intro r
    have h_exists_120 : basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b (translate_coordinates b x (π * exists_uniform_adjoint_residual_bound b r))) = basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b c) ↔
        basis_coordinates_mod b s (π * exists_uniform_adjoint_residual_bound b r) = basis_coordinates_mod b s (exists_uniform_adjoint_residual_bound b c - exists_uniform_adjoint_residual_bound b x) := by
      rw [coordinates_translate_mod b h_arg_13166, basis_coordinates_mod_add, basis_coordinates_mod_sub, eq_sub_iff_add_eq, add_comm]
    rw [← Finset.card_filter, card_affine_coordinate_fiber b hNM]
    exact if_congr h_exists_120 rfl rfl
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_congr rfl fun r _ => e1 r,
    ← Finset.card_filter, card_reduction_fiber b ι hπ h_lt_60, map_sub, sub_eq_zero]

end com_125.Field.IdealResidues
