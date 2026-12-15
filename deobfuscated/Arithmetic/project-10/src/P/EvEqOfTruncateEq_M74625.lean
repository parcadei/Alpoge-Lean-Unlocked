module
public import P.MulEqOfComplexStructureCommutator_M56443

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.Core

variable {p : ℕ} [Fact p.Prime]

section h_arg_10860
variable {S : Type} [CommRing S]

theorem plane_model_iff_truncate_eq {n : ℕ} {a b : WittVector p S} :
    MonicPlaneModel n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h k k.isLt
  · intro h k hk
    have := congrArg (TruncatedWittVector.coeff ⟨k, hk⟩) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] [CommRing S] in
theorem monic_plane_model_symm {n : ℕ} {a b : WittVector p S} (h : MonicPlaneModel n a b) : MonicPlaneModel n b a :=
  fun k hk => (h k hk).symm

omit [Fact p.Prime] [CommRing S] in
theorem monic_plane_model_trans {n : ℕ} {a b c : WittVector p S} (h₁ : MonicPlaneModel n a b) (h₂ : MonicPlaneModel n b c) : MonicPlaneModel n a c :=
  fun k hk => (h₁ k hk).trans (h₂ k hk)

theorem monic_plane_model_mul {n : ℕ} {a a' c c' : WittVector p S} (ha : MonicPlaneModel n a a') (hc : MonicPlaneModel n c c') :
    MonicPlaneModel n (a * c) (a' * c') := by
  rw [plane_model_iff_truncate_eq] at ha hc ⊢
  rw [map_mul, map_mul, ha, hc]

theorem monic_plane_model_map {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S} (h : MonicPlaneModel n a b) :
    MonicPlaneModel n (WittVector.map f a) (WittVector.map f b) := fun k hk => by
  rw [WittVector.map_coeff, WittVector.map_coeff, h k hk]

theorem truncate_aeval {ι : Type} (n : ℕ) (x : ι → WittVector p S) (P : MvPolynomial ι ℤ) :
    WittVector.truncate n (aeval x P) = aeval (fun l => WittVector.truncate n (x l)) P :=
  MvPolynomial.comp_aeval_apply x (WittVector.truncate n).toIntAlgHom P

theorem monic_plane_model_aeval {ι : Type} {n : ℕ} {x x' : ι → WittVector p S} (h : ∀ l, MonicPlaneModel n (x l) (x' l))
    (P : MvPolynomial ι ℤ) : MonicPlaneModel n (aeval x P) (aeval x' P) := by
  have hf : (fun l => WittVector.truncate n (x l)) = fun l => WittVector.truncate n (x' l) :=
    funext fun l => plane_model_iff_truncate_eq.mp (h l)
  rw [plane_model_iff_truncate_eq, truncate_aeval, truncate_aeval, hf]

theorem is_unit_truncate_of_coeff_zero [CharP S p] (n : ℕ) {a : WittVector p S} (ha : IsUnit (a.coeff 0)) :
    IsUnit (WittVector.truncate n a) := by
  obtain ⟨u, hu⟩ := ha
  let t : WittVector p S := WittVector.teichmuller p (↑u⁻¹ : S)
  let m : WittVector p S := 1 - a * t
  have hm0 : m.coeff 0 = 0 := by
    show WittVector.constantCoeff m = 0
    have ha0 : WittVector.constantCoeff a = ↑u := hu.symm
    have exc_101 : WittVector.constantCoeff t = ↑u⁻¹ := WittVector.teichmuller_coeff_zero p _
    simp only [m, map_sub, map_one, map_mul, ha0, exc_101, Units.mul_inv, sub_self]
  have hm : ∀ k, MultivariatePolynomial_2.MultivariateRelations_1.Z k (m ^ k) := by
    intro k
    induction k with
    | zero => exact fun l hl => absurd hl (Nat.not_lt_zero l)
    | succ k ih =>
      rw [pow_succ]
      refine MultivariatePolynomial_2.MultivariateRelations_1.Z.mul ih fun l hl => ?_
      obtain rfl : l = 0 := by omega
      exact hm0
  have hnil : IsNilpotent (WittVector.truncate n m) := ⟨n, by
    rw [← map_pow]
    exact TruncatedWittVector.ext fun l => by
      rw [WittVector.coeff_truncate, hm n l l.isLt, TruncatedWittVector.coeff_zero]⟩
  have h1 := hnil.isUnit_one_sub
  have h2 : 1 - WittVector.truncate n m = WittVector.truncate n a * WittVector.truncate n t := by
    rw [← map_one (WittVector.truncate n), ← map_sub, ← map_mul]
    simp [m]
  rw [h2] at h1
  exact isUnit_of_mul_isUnit_left h1

theorem monic_plane_model_cancel [CharP S p] {n : ℕ} {a c c' : WittVector p S} (ha : IsUnit (a.coeff 0))
    (h : MonicPlaneModel n (a * c) (a * c')) : MonicPlaneModel n c c' := by
  rw [plane_model_iff_truncate_eq, map_mul, map_mul] at h
  exact plane_model_iff_truncate_eq.mpr ((is_unit_truncate_of_coeff_zero n ha).mul_left_cancel h)

end h_arg_10860

section Evaluation
variable {K : Type} [CommRing K] {ι : Type}

omit [Fact p.Prime] in
theorem ev_eq_of_truncate_eq {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] {z z' : WittCoordinateLift p ι S}
    (h : ∀ l, MonicPlaneModel (dep l) (z l) (z' l)) (Q : Pol_101 K dep) : ev K dep z Q = ev K dep z' Q := by
  have hf : (fun v : RelationTerm dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, hf]

theorem eval_witt_map {dep : ι → ℕ} {S S' : Type} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (f : S →ₐ[K] S') (z : WittCoordinateLift p ι S) (Q : Pol_101 K dep) : ev K dep (WittCoordinateLift.map f.toRingHom z) Q = f (ev K dep z Q) := by
  simp only [ev, WittCoordinateLift.map, MvPolynomial.comp_aeval_apply, WittVector.map_coeff]
  rfl

theorem universal_lift_monic_plane_model {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S) (l : ι) :
    MonicPlaneModel (dep l) (WittCoordinateLift.map (ev K dep x).toRingHom (exists_universal_support_polynomial p dep K) l) (x l) := by
  intro k hk
  show (WittVector.map _ (exists_universal_support_polynomial p dep K l)).coeff k = _
  rw [WittVector.map_coeff]
  have hu : (exists_universal_support_polynomial p dep K l).coeff k = X (⟨(l, k), hk⟩ : RelationTerm dep) := by
    show (if h : k < dep l then X (⟨(l, k), h⟩ : RelationTerm dep) else 0) = _
    simp only [hk, ↓reduceDIte]
  rw [hu]
  exact MvPolynomial.aeval_X _ _

theorem witt_aeval_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : WittCoordinateLift p ι S)
    (P : MvPolynomial ι ℤ) : aeval (WittCoordinateLift.map f z) P = WittVector.map f (aeval z P) :=
  (MvPolynomial.comp_aeval_apply z (WittVector.map f).toIntAlgHom P).symm

theorem witt_lift_eval_coeff {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S) (P : MvPolynomial ι ℤ)
    {k : ℕ} (hk : k < n) :
    (aeval x P).coeff k = ev K (fun _ => n) x ((aeval (exists_universal_support_polynomial p (fun _ : ι => n) K) P).coeff k) := by
  have h := monic_plane_model_aeval (fun l => universal_lift_monic_plane_model (K := K) (dep := fun _ : ι => n) x l) P
  rw [← h k hk, witt_aeval_map, WittVector.map_coeff]
  rfl

end Evaluation

end w_arith.exists_symplectic_action_with_shift.Loc

open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.Core Ari_102.PrimeLocalAnalysis in
theorem w_arith.exists_symplectic_action_with_shift.Loc.universal_witt_vectors : w_arith.exists_symplectic_action_with_shift.Loc.cyclotomic_coordinate_condition := by
  intro p _ σ ν ζ n D b i Q₀ R Ω _ _ j y hn hj h_mem_2233
  set U := exists_universal_support_polynomial p (fun _ : σ ⊕ ν => n) (padic_matrix_set_transform p) with hU
  set d : Pol_101 (padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) := (aeval U D).coeff 0 with h_arg_11332
  have hx0 : ∀ (S : Type) [CommRing S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S),
      (aeval x D).coeff 0 = ev (padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x d :=
    fun S _ _ x => witt_lift_eval_coeff x D hn
  have h_loc_2026 : j d = (aeval (WittCoordinateLift.map j.toRingHom U) D).coeff 0 := by
    rw [witt_aeval_map, WittVector.map_coeff]
    rfl
  by_cases has_matrix_derivative_at_ratio : (aeval (WittCoordinateLift.map j.toRingHom U) D).coeff 0 = 0
  · have hd : d = 0 := hj (by rw [h_loc_2026, has_matrix_derivative_at_ratio, map_zero])
    intro S _ _ x y' hunit _
    rw [hx0, hd, map_zero] at hunit
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hunit)
    exact Subsingleton.elim _ _
  obtain ⟨hB, hC⟩ := h_mem_2233.resolve_left has_matrix_derivative_at_ratio
  have hd : d ≠ 0 := fun h => has_matrix_derivative_at_ratio (by rw [← h_loc_2026, h, map_zero])
  have h_loc_2036 : IsUnit (j d) := IsUnit.mk0 _ (by rw [h_loc_2026]; exact has_matrix_derivative_at_ratio)
  have ten_101 : ∀ s : Submonoid.powers d, IsUnit (j s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using h_loc_2036.pow k
  let j' : Localization.Away d →ₐ[padic_matrix_set_transform p] Ω := IsLocalization.liftAlgHom (M := Submonoid.powers d) ten_101
  let generator_mem_piece : Pol_101 (padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) →ₐ[padic_matrix_set_transform p] Localization.Away d := IsScalarTower.toAlgHom (padic_matrix_set_transform p) _ _
  have h_loc_21466 : ∀ a, j' (generator_mem_piece a) = j a := fun a => by
    simp [j', generator_mem_piece, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have h_inj_60 : Function.Injective (algebraMap (Pol_101 (padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n)) (Localization.Away d)) :=
    IsLocalization.injective (M := Submonoid.powers d) (S := Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have h_inj_33 : Function.Injective j' :=
    (IsLocalization.lift_injective_iff (M := Submonoid.powers d) (S := Localization.Away d)
      (g := j.toRingHom) ten_101).mpr fun a c => ⟨fun h => by rw [h_inj_60 h], fun h => by rw [hj h]⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) Ω).injective p
  have : Nontrivial (Localization.Away d) := h_inj_60.nontrivial
  have : CharP (Localization.Away d) p :=
    charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) (Localization.Away d)).injective p
  set prime_measure_space : WittCoordinateLift p (σ ⊕ ν) (Localization.Away d) := WittCoordinateLift.map generator_mem_piece.toRingHom U with h_loc_21316
  have hDL : IsUnit ((aeval prime_measure_space D).coeff 0) := by
    rw [h_loc_21316, witt_aeval_map, WittVector.map_coeff]
    simpa [generator_mem_piece] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  have hY : ∀ w, ∃ level_operator_lattice_pairs : WittVector p (Localization.Away d), MonicPlaneModel n (aeval prime_measure_space D * level_operator_lattice_pairs) (aeval prime_measure_space (b w)) := by
    intro w
    obtain ⟨level_operator_lattice_pairs, h_le_5722⟩ := WittVector.truncate_surjective (p := p) (n := n) (R := Localization.Away d)
      ((is_unit_truncate_of_coeff_zero n hDL).unit⁻¹ * WittVector.truncate n (aeval prime_measure_space (b w)))
    refine ⟨level_operator_lattice_pairs, plane_model_iff_truncate_eq.mpr ?_⟩
    rw [map_mul, h_le_5722, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  choose Y hY using hY
  have h_loc_15654 : WittCoordinateLift.map j'.toRingHom prime_measure_space = WittCoordinateLift.map j.toRingHom U := by
    funext l
    refine WittVector.ext fun k => ?_
    simp only [h_loc_21316, WittCoordinateLift.map, WittVector.map_coeff]
    exact h_loc_21466 _
  have h_loc_14607 : IsUnit ((aeval (WittCoordinateLift.map j.toRingHom U) D).coeff 0) := IsUnit.mk0 _ has_matrix_derivative_at_ratio
  have h_loc_24615 : ∀ w, MonicPlaneModel n (WittVector.map j'.toRingHom (Y w)) (y w) := by
    intro w
    refine monic_plane_model_cancel h_loc_14607 ?_
    have h1 := monic_plane_model_map j'.toRingHom (hY w)
    rw [map_mul, ← witt_aeval_map, ← witt_aeval_map, h_loc_15654] at h1
    rw [hB w]
    exact h1
  have E : generator_mem_piece (ev (padic_matrix_set_transform p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)
      = generator_mem_piece ((U (.inr i)).coeff 0) ^ p ^ (n - 1) * ev (padic_matrix_set_transform p) (fun _ : ζ => n) Y R := by
    apply h_inj_33
    have e1 : ev (padic_matrix_set_transform p) (fun _ : σ => n) (fun l => WittCoordinateLift.map j.toRingHom U (.inl l)) Q₀
        = j (ev (padic_matrix_set_transform p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀) :=
      eval_witt_map j (fun l => U (.inl l)) Q₀
    have spe_100 : ev (padic_matrix_set_transform p) (fun _ : ζ => n) y R = j' (ev (padic_matrix_set_transform p) (fun _ : ζ => n) Y R) := by
      rw [← eval_witt_map]
      exact ev_eq_of_truncate_eq (fun w => monic_plane_model_symm (h_loc_24615 w)) R
    rw [map_mul, map_pow, h_loc_21466, h_loc_21466, ← e1, ← spe_100]
    simpa only [WittCoordinateLift.map, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hC
  intro S _ _ x y' hunit heq
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) S).injective p
  set φ := ev (padic_matrix_set_transform p) (fun _ : σ ⊕ ν => n) x with hφ
  have h_diff_31 : IsUnit (φ d) := by
    rw [← hx0 S x]
    exact hunit
  have h_loc_14875 : ∀ s : Submonoid.powers d, IsUnit (φ s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using h_diff_31.pow k
  let φ' : Localization.Away d →ₐ[padic_matrix_set_transform p] S := IsLocalization.liftAlgHom (M := Submonoid.powers d) h_loc_14875
  have h_loc_7601 : ∀ a, φ' (generator_mem_piece a) = φ a := fun a => by
    simp [φ', generator_mem_piece, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hUx : ∀ l, MonicPlaneModel n (WittCoordinateLift.map φ.toRingHom U l) (x l) := fun l =>
    universal_lift_monic_plane_model (K := padic_matrix_set_transform p) (dep := fun _ : σ ⊕ ν => n) x l
  have h_loc_24700 : ∀ l, MonicPlaneModel n (WittCoordinateLift.map φ'.toRingHom prime_measure_space l) (x l) := by
    intro l
    have e : WittCoordinateLift.map φ'.toRingHom prime_measure_space l = WittCoordinateLift.map φ.toRingHom U l := by
      refine WittVector.ext fun k => ?_
      simp only [h_loc_21316, WittCoordinateLift.map, WittVector.map_coeff]
      exact h_loc_7601 _
    rw [e]
    exact hUx l
  have h_mem_152 : ∀ w, MonicPlaneModel n (WittVector.map φ'.toRingHom (Y w)) (y' w) := by
    intro w
    refine monic_plane_model_cancel hunit (monic_plane_model_trans ?_ (monic_plane_model_symm (heq w)))
    have h1 := monic_plane_model_map φ'.toRingHom (hY w)
    rw [map_mul, ← witt_aeval_map, ← witt_aeval_map] at h1
    exact monic_plane_model_trans (monic_plane_model_mul (monic_plane_model_symm (monic_plane_model_aeval h_loc_24700 D)) fun _ _ => rfl)
      (monic_plane_model_trans h1 (monic_plane_model_aeval h_loc_24700 (b w)))
  have e1 : ev (padic_matrix_set_transform p) (fun _ : σ => n) (fun l => x (.inl l)) Q₀
      = φ' (generator_mem_piece (ev (padic_matrix_set_transform p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)) := by
    rw [h_loc_7601, ← eval_witt_map]
    exact ev_eq_of_truncate_eq (fun l => monic_plane_model_symm (hUx (.inl l))) Q₀
  have e2 : (x (.inr i)).coeff 0 = φ' (generator_mem_piece ((U (.inr i)).coeff 0)) := by
    rw [h_loc_7601, ← (hUx (.inr i)) 0 hn]
    simp [WittCoordinateLift.map, WittVector.map_coeff]
  have spe_100 : ev (padic_matrix_set_transform p) (fun _ : ζ => n) y' R = φ' (ev (padic_matrix_set_transform p) (fun _ : ζ => n) Y R) := by
    rw [← eval_witt_map]
    exact ev_eq_of_truncate_eq (fun w => monic_plane_model_symm (h_mem_152 w)) R
  rw [e1, e2, spe_100, E, map_mul, map_pow]
