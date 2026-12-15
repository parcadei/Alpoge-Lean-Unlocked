module
public import P.BasisCoordinatesMod_M45971
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
namespace BasisCoordinates
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {m : ℕ}

theorem basis_coordinates_mod_add (v v' : O) : basis_coordinates_mod b m (v + v') = basis_coordinates_mod b m v + basis_coordinates_mod b m v' := by
  funext j
  simp [basis_coordinates_mod]

theorem basis_coordinates_mod_zsmul (w : O) : basis_coordinates_mod b m ((m : ℤ) • w) = 0 := by
  funext j
  simp only [basis_coordinates_mod, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem basis_coordinates_mod_lift_1 [NeZero m] (x : mem_of_coordinate_extension D m) : basis_coordinates_mod b m (exists_uniform_adjoint_residual_bound b x) = x := by
  funext j
  simp only [basis_coordinates_mod, exists_uniform_adjoint_residual_bound]
  rw [Module.Basis.repr_sum_self]
  simp

theorem exists_smul_of_coordinates_mod_eq {v v' : O} (h : basis_coordinates_mod b m v = basis_coordinates_mod b m v') :
    ∃ w : O, v = v' + (m : ℤ) • w := by
  have hd : ∀ j, (m : ℤ) ∣ b.repr v j - b.repr v' j := fun j =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h j).symm
  refine ⟨∑ j, ((b.repr v j - b.repr v' j) / m) • b j, b.repr.injective (Finsupp.ext fun j => ?_)⟩
  simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_sum_self]
  rw [Int.mul_ediv_cancel' (hd j)]
  ring

theorem basis_coordinates_mod_mul_congr (t : O) {v v' : O} (h : basis_coordinates_mod b m v = basis_coordinates_mod b m v') :
    basis_coordinates_mod b m (t * v) = basis_coordinates_mod b m (t * v') := by
  obtain ⟨w, rfl⟩ := exists_smul_of_coordinates_mod_eq b h
  rw [mul_add, mul_smul_comm, basis_coordinates_mod_add, basis_coordinates_mod_zsmul, add_zero]

def phi_algebra_map_mul (t : O) (x : mem_of_coordinate_extension D m) : mem_of_coordinate_extension D m := basis_coordinates_mod b m (t * exists_uniform_adjoint_residual_bound b x)

theorem coordinates_mod_affine [NeZero m] {v l t v' : O} (h : v = l + t * v') :
    basis_coordinates_mod b m v = basis_coordinates_mod b m l + phi_algebra_map_mul b t (basis_coordinates_mod b m v') := by
  rw [h, basis_coordinates_mod_add]
  unfold phi_algebra_map_mul
  rw [basis_coordinates_mod_mul_congr b t (basis_coordinates_mod_lift_1 b (basis_coordinates_mod b m v')).symm]

theorem probability_biunion_le_sum {ι : Type} (s : Finset ι) (A : ι → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, thi_100 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, ResidueSums.measure_eq_zero_of_forall_not_1 (fun ω h => by simp at h)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (ResidueSums.measure_le_add_of_cover (B := A i) (C := fun ω => ∃ i ∈ s, A i ω) ?_) (by linarith)
    intro ω h1 h2 h3
    obtain ⟨i', hi', h⟩ := h3
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact h1 h
    · exact h2 ⟨i', hi', h⟩

variable (n k : ℕ) (a : ℕ → O)

def recursive_residue_sequence (g : ℕ → mem_of_coordinate_extension D m) : ℕ → mem_of_coordinate_extension D m
  | 0 => g n
  | d + 1 => if k < n - (d + 1) then g (n - (d + 1)) + phi_algebra_map_mul b (a (n - (d + 1))) (recursive_residue_sequence g d)
      else g (n - (d + 1))

def sequence_coordinate_difference (g : ℕ → mem_of_coordinate_extension D m) (j : ℕ) : mem_of_coordinate_extension D m := recursive_residue_sequence b n k a g (n - j)

theorem residue_recursion_end (g : ℕ → mem_of_coordinate_extension D m) : sequence_coordinate_difference b n k a g n = g n := by
  simp [sequence_coordinate_difference, recursive_residue_sequence]

theorem residue_recursion_step (g : ℕ → mem_of_coordinate_extension D m) {j : ℕ} (hkj : k < j) (hjn : j < n) :
    sequence_coordinate_difference b n k a g j = g j + phi_algebra_map_mul b (a j) (sequence_coordinate_difference b n k a g (j + 1)) := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [sequence_coordinate_difference, e1, recursive_residue_sequence, e2, ite_eq_left hkj]
  rfl

theorem residue_recursion_of_le_cutoff (g : ℕ → mem_of_coordinate_extension D m) {j : ℕ} (hkj : ¬ k < j) (hjn : j < n) : sequence_coordinate_difference b n k a g j = g j := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [sequence_coordinate_difference, e1, recursive_residue_sequence, e2, ite_eq_right hkj]

def extend_coordinate_family_1 (g : Fin (n + 1) → mem_of_coordinate_extension D m) (j : ℕ) : mem_of_coordinate_extension D m := if h : j < n + 1 then g ⟨j, h⟩ else 0

theorem extend_fin_apply_of_lt (g : Fin (n + 1) → mem_of_coordinate_extension D m) {j : ℕ} (hj : j < n + 1) : extend_coordinate_family_1 n g j = g ⟨j, hj⟩ := by
  simp [extend_coordinate_family_1, hj]

def exi_200 (g : Fin (n + 1) → mem_of_coordinate_extension D m) : Fin (n + 1) → mem_of_coordinate_extension D m := fun j => sequence_coordinate_difference b n k a (extend_coordinate_family_1 n g) j

def transform_extension_coordinates (e : Fin (n + 1) → mem_of_coordinate_extension D m) : Fin (n + 1) → mem_of_coordinate_extension D m := fun j =>
  if k < (j : ℕ) ∧ (j : ℕ) < n then e j - phi_algebra_map_mul b (a j) (extend_coordinate_family_1 n e (j + 1)) else e j

theorem modular_family_right_inverse (g : Fin (n + 1) → mem_of_coordinate_extension D m) : transform_extension_coordinates b n k a (exi_200 b n k a g) = g := by
  funext ⟨j, hj⟩
  simp only [transform_extension_coordinates, exi_200, Fin.val_mk]
  split_ifs with h
  · have h1 : extend_coordinate_family_1 n (exi_200 b n k a g) (j + 1) = sequence_coordinate_difference b n k a (extend_coordinate_family_1 n g) (j + 1) := by
      rw [extend_fin_apply_of_lt n _ (show j + 1 < n + 1 by omega)]
      rfl
    rw [h1, residue_recursion_step b n k a _ h.1 h.2, extend_fin_apply_of_lt n g hj, add_sub_cancel_right]
  · by_cases hjn : j < n
    · rw [residue_recursion_of_le_cutoff b n k a _ (fun hk => h ⟨hk, hjn⟩) hjn, extend_fin_apply_of_lt n g hj]
    · obtain rfl : j = n := by omega
      rw [residue_recursion_end, extend_fin_apply_of_lt _    g hj]

theorem injective_triangular_update : Function.Injective (exi_200 b n k a (m := m)) :=
  Function.LeftInverse.injective (modular_family_right_inverse b n k a)

def extension_product_equiv [NeZero m] : (Fin (n + 1) → mem_of_coordinate_extension D m) ≃ (Fin (n + 1) → mem_of_coordinate_extension D m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (injective_triangular_update b n k a))

theorem basis_coordinate_error_estimate [NeZero m] (hk : k ≤ n) (ℓ H : ℕ → characteristic_locus → O) {F : characteristic_locus → (Fin (n + 1) → mem_of_coordinate_extension D m)}
    (hF : siegel_uniformization_1 F) (ε : Fin (n + 1) → ℝ)
    (h_monic_44 : ∀ j : Fin (n + 1), thi_100 (fun ω => F ω j ≠ basis_coordinates_mod b m (ℓ j ω)) ≤ ε j) {w : ℝ} (hw : 0 ≤ w)
    (hei_109 : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n → thi_100 (fun ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω) ≤ w) :
    ∃ E : characteristic_locus → (Fin (n + 1) → mem_of_coordinate_extension D m), siegel_uniformization_1 E ∧
      thi_100 (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ basis_coordinates_mod b m (H j ω)) ≤ ∑ j, ε j + n * w := by
  refine ⟨fun ω => extension_product_equiv b n k a (F ω), FiniteMeasureModels.siegel_uniformization_comp_equiv hF _, ?_⟩
  have key : ∀ ω, (∀ j : Fin (n + 1), F ω j = basis_coordinates_mod b m (ℓ j ω)) →
      (∀ j ∈ Finset.Ioo k n, H j ω = ℓ j ω + a j * H (j + 1) ω) →
      ∀ d j, n - j = d → j < n + 1 → j ≠ k → sequence_coordinate_difference b n k a (extend_coordinate_family_1 n (F ω)) j = basis_coordinates_mod b m (H j ω) := by
    intro ω hF' hC d
    induction d with
    | zero =>
      intro j hd hj hjk
      have analytic_bound_of_normalizer_reduction : k < n := by omega
      rw [show j = n by omega, residue_recursion_end, htop analytic_bound_of_normalizer_reduction, extend_fin_apply_of_lt n _ (Nat.lt_succ_self n)]
      exact hF' ⟨n, Nat.lt_succ_self n⟩
    | succ d ih =>
      intro j hd hj hjk
      have hjn : j < n := by omega
      have h_le_4490 : extend_coordinate_family_1 n (F ω) j = basis_coordinates_mod b m (ℓ j ω) := by
        rw [extend_fin_apply_of_lt n _ hj]
        exact hF' ⟨j, hj⟩
      by_cases hkj : k < j
      · rw [residue_recursion_step b n k a _ hkj hjn, ih (j + 1) (by omega) (by omega) (by omega), h_le_4490]
        exact (coordinates_mod_affine b (hC j (Finset.mem_Ioo.mpr ⟨hkj, hjn⟩))).symm
      · rw [residue_recursion_of_le_cutoff b n k a _ hkj hjn, h_le_4490, hei_109 j (by omega)]
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ extension_product_equiv b n k a (F ω) j ≠ basis_coordinates_mod b m (H j ω)) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), F ω j ≠ basis_coordinates_mod b m (ℓ j ω)) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a j * H (j + 1) ω) := by
    rintro ω ⟨j, hjk, eva_108⟩
    by_contra hc
    push_neg at hc
    exact eva_108 (key ω (fun j => hc.1 j (Finset.mem_univ _)) hc.2 _ j rfl j.2 hjk)
  refine le_trans (ResidueSums.event_functional_mono hsub) (le_trans (ResidueSums.measure_le_add_of_cover (fun ω h1 h2 h => h.elim h1 h2)) ?_)
  refine add_le_add ?_ ?_
  · exact le_trans (probability_biunion_le_sum Finset.univ (fun j ω => F ω j ≠ basis_coordinates_mod b m (ℓ j ω)))
      (Finset.sum_le_sum fun j _ => h_monic_44 j)
  · refine le_trans (probability_biunion_le_sum (Finset.Ioo k n) (fun j ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω))
      (le_trans (Finset.sum_le_sum fun j hj =>
        hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2) ?_)
    rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
    gcongr
    exact_mod_cast (by omega : n - k - 1 ≤ n)

end BasisCoordinates
end com_125.Field
