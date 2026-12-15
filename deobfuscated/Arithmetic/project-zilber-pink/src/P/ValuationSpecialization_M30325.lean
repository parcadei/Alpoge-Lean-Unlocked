import P.PadicComplexValuation_M83859

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex Module
variable {n r : ℕ} {L : IntegralLieBracket n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

section
variable {e f h g v : complex_coordinate_condition n ℂ} {a s : ℂ}
theorem eigenvalue_shift_of_pow (hg : B L h g = a • g) (wed_100 : B L h v = s • v) (k : ℕ) : B L h ((B L g ^ k) v) = (s + k * a) • (B L g ^ k) v := by
  induction k with
  | zero => simpa using wed_100
  | succ k ih => rw [pow_succ', End.mul_apply, eval_complexity_bound, hg, ih, map_smul, map_smul, LinearMap.smul_apply]; push_cast; module
theorem valuation_specialization (hg : B L h g = a • g) (wed_100 : B L h v = s • v) (a0 : a ≠ 0) (v0 : v ≠ 0) :
    ∃ k : ℕ, (B L g ^ k) v ≠ 0 ∧ B L g ((B L g ^ k) v) = 0 := by
  by_contra! c
  have : ∀ k : ℕ, (B L g ^ k) v ≠ 0 := fun k => by
    induction k with
    | zero => exact v0
    | succ k ih => rw [pow_succ']; exact c k ih
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ => s + k * a)
    (fun k l z => Nat.cast_injective (mul_right_cancel₀ a0 (add_left_cancel z))) (fun k => End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.2 (eigenvalue_shift_of_pow hg wed_100 k), this k⟩) (End.finite_hasEigenvalue (B L h))
variable (lie_generators_eq_smul : B L e f = h) (he : B L h e = (2 : ℂ) • e) (hf : B L h f = -(2 : ℂ) • f)
include lie_generators_eq_smul he hf
theorem eigenvalue_is_integer (wed_100 : B L h v = s • v) (v0 : v ≠ 0) : ∃ k : ℤ, s = k := by
  obtain ⟨k, u0, u1⟩ := valuation_specialization he wed_100 two_ne_zero v0
  have mem_subfield_of_algebraic_sequence := eigenvalue_shift_of_pow he wed_100 k
  generalize (B L e ^ k) v = u at *
  obtain ⟨l, wei_121, tez_100⟩ := valuation_specialization hf mem_subfield_of_algebraic_sequence (neg_ne_zero.2 two_ne_zero) u0
  have : ∀ l : ℕ, B L e (B L f ((B L f ^ l) u)) = ((l + 1) * (s + k * 2 - l)) • (B L f ^ l) u := fun l => by
    induction l with
    | zero => rw [eval_complexity_bound, lie_generators_eq_smul, pow_zero, End.one_apply, u1, mem_subfield_of_algebraic_sequence]; simp
    | succ l ih => rw [eval_complexity_bound, lie_generators_eq_smul, eigenvalue_shift_of_pow hf mem_subfield_of_algebraic_sequence, pow_succ', End.mul_apply, ih, map_smul]; push_cast; module
  have z := (smul_eq_zero.1 ((this l).symm.trans (by rw [tez_100, map_zero]))).resolve_right wei_121
  exact ⟨l - k * 2, by push_cast; linear_combination (mul_eq_zero.1 z).resolve_left (Nat.cast_add_one_ne_zero l)⟩
theorem exists_nat_add_four_eq_quadratic_value (e0 : e ≠ 0) : ∃ N : ℕ, h ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ h = (N + 4 : ℕ) := by
  have ev : ∀ z, z ∈ (ad L ℂ h * ad L ℂ h).charpoly.roots ↔ ∃ x, x ≠ 0 ∧ B L h (B L h x) = z • x := fun z => by
    rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm, bracket_eq_ad_mul_vec_1, mulVec_mulVec]
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem ((ev 4).2 ⟨e, e0, by rw [he, map_smul, he]; module⟩)
  obtain ⟨N, hN⟩ := multiset_sum_mem (S := AddMonoidHom.mrange (Nat.castAddMonoidHom ℂ)) R fun z m => by
    obtain ⟨x, x0, hx⟩ := (ev z).1 (hR ▸ Multiset.mem_cons_of_mem m)
    obtain ⟨s, rfl⟩ := IsAlgClosed.exists_eq_mul_self z
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s * s = k * k := by
      by_cases c : B L h x + s • x = 0
      · exact (eigenvalue_is_integer lie_generators_eq_smul he hf (s := -s) (by rw [neg_smul, eq_neg_of_add_eq_zero_left c]) x0).imp fun k z => by
          rw [← z, neg_mul_neg]
      · exact (eigenvalue_is_integer lie_generators_eq_smul he hf (s := s) (by rw [map_add, hx, map_smul]; module) c).imp fun k z => by rw [z]
    exact ⟨k.natAbs * k.natAbs, by rw [hk, ← Int.cast_mul, ← Int.natAbs_mul_self]; exact (Int.cast_natCast _).symm⟩
  exact ⟨N, by rw [dot_killing_mul_vec_eq_trace_2, trace_eq_sum_roots_charpoly, hR, Multiset.sum_cons, ← hN, add_comm]; simp⟩
end

section
variable {e f : Fin r → complex_coordinate_condition n ℂ} {H : Submodule ℂ (complex_coordinate_condition n ℂ)} {β : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ →ₗ[ℂ] ℂ}
theorem pairing_submodule_inclusion (a : ∀ x ∈ H, ∀ i, B L x (e i) ∈ eventually_zero_of_wronskian_eq_zero L e e ∧ B L x (f i) ∈ eventually_zero_of_wronskian_eq_zero L f f) (b : ∀ i j, B L (f j) (e i) ∈ H) (j : Fin r) :
    f j ∈ trdeg_of_independent_coordinate_polynomials L (H ⊔ (eventually_zero_of_wronskian_eq_zero L e e ⊔ eventually_zero_of_wronskian_eq_zero L f f)) (H ⊔ (eventually_zero_of_wronskian_eq_zero L e e ⊔ eventually_zero_of_wronskian_eq_zero L f f)) ⊓ (H ⊔ (eventually_zero_of_wronskian_eq_zero L e e ⊔ eventually_zero_of_wronskian_eq_zero L f f)) := by
  have k : ∀ x ∈ eventually_zero_of_wronskian_eq_zero L f f, x ∈ H ⊔ (eventually_zero_of_wronskian_eq_zero L e e ⊔ eventually_zero_of_wronskian_eq_zero L f f) := fun x m => Submodule.mem_sup_right (Submodule.mem_sup_right m)
  have sp : ∀ (v : complex_coordinate_condition n ℂ) (P Q R : Submodule ℂ (complex_coordinate_condition n ℂ)), (∀ x ∈ P, B L v x ∈ R) → (∀ x ∈ Q, B L v x ∈ R) →
      ∀ x ∈ P ⊔ Q, B L v x ∈ R := fun v P Q R u w x => sup_le (c := R.comap (B L v)) u w (x := x)
  have c : f j ∈ trdeg_of_independent_coordinate_polynomials L (eventually_zero_of_wronskian_eq_zero L e e) (H ⊔ eventually_zero_of_wronskian_eq_zero L e e) := mem_comap_height_bound (fun v m => sp _ _ _ _ (fun x u => Submodule.mem_sup_right (by
      rw [prod_linear_combinations_eq_det_smul]; exact neg_mem (mem_bilinear_preimage_iff.1 (mem_comap_height_bound mem_span_pow_mono fun i => ⟨(a x u i).1, (a x u i).1⟩) v m)))
    fun x u => Submodule.mem_sup_right (bracket_mem m u)) fun i => ⟨Submodule.mem_sup_left (b i j), Submodule.mem_sup_left (b i j)⟩
  exact ⟨mem_bilinear_preimage_iff.2 (sp _ _ _ _ (fun x u => k _ (by rw [prod_linear_combinations_eq_det_smul]; exact neg_mem (a x u j).2))
    (sp _ _ _ _ (fun x u => sup_le_sup_left le_sup_left H (mem_bilinear_preimage_iff.1 c x u)) fun x u => k _ (bracket_mem (basis_vector_mem j) u))), k _ (basis_vector_mem j)⟩
variable (inv : ∀ x u v, β (B L x u) v = -β u (B L x v))
include inv
theorem mat_110 {ρ h : complex_coordinate_condition n ℂ} (a : ∀ i, B L ρ (e i) = e i) (b : B L ρ h = 0) : eventually_zero_of_wronskian_eq_zero L e e ≤ LinearMap.ker (β h) := by
  have m : ∀ i, e i ∈ ⨆ k : ℕ, End.eigenspace (B L ρ) (k + 1) := fun i =>
    Submodule.mem_iSup_of_mem 0 (End.mem_eigenspace_iff.2 (by simp [a]))
  have ind : ∀ R : Submodule ℂ (complex_coordinate_condition n ℂ), (∀ (k : ℕ) x, B L ρ x = (k + 1 : ℂ) • x → x ∈ R) →
      ∀ x ∈ ⨆ k : ℕ, End.eigenspace (B L ρ) (k + 1), x ∈ R := fun R u x =>
    iSup_le (a := R) (fun k x v => u k x (End.mem_eigenspace_iff.1 v)) (x := x)
  have s : ∀ x ∈ ⨆ k : ℕ, End.eigenspace (B L ρ) (k + 1), ∀ y ∈ ⨆ k : ℕ, End.eigenspace (B L ρ) (k + 1),
      B L x y ∈ ⨆ k : ℕ, End.eigenspace (B L ρ) (k + 1) := fun x u => mem_bilinear_preimage_iff.1 (ind _ (fun k x u => mem_bilinear_preimage_iff.2 fun y v =>
    (Submodule.mem_comap (f := B L x)).1 (ind _ (fun l y v => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem (k + l + 1 : ℕ)
      ((End.mem_eigenspace_iff (R := ℂ)).2 (by
    rw [eval_complexity_bound, u, v, map_smul, map_smul, LinearMap.smul_apply]
    push_cast; module)))) y v)) x u)
  refine (valuation_mixed_terms_le s fun i => ⟨m i, m i⟩).trans
    (ind _ fun k x u => LinearMap.mem_ker.2 (mul_left_cancel₀ (Nat.cast_add_one_ne_zero k) ?_))
  · rw [← smul_eq_mul, ← map_smul, ← u, ← neg_inj, ← inv, b]; simp
theorem proportional_of_torsion {J : complex_coordinate_condition n ℝ} (P : ComplexVectorPairData L J E A ⊤) (auxiliary_polynomial_substitution_1 : ∀ x y, β x y = β y x) (ga : ∀ σ x, β x = 0 → β (S σ x) = 0) {o : Fin r}
    (z : β (B L (P.e o) (P.f o)) (B L (P.e o) (P.f o)) = 0) (x : complex_coordinate_condition n ℂ) : β x = 0 := by
  have t := exi_200 P
  have sum_vanishes_iff_on_uniqueness_sets : ∀ x, x ∈ exists_uniform_bound_of_small_sq_integral (⊤ : RootCorootAxioms n) := fun x => mem_cell_iff_scaled_bounds.2 fun _ => trivial
  obtain ⟨d, d1, d2⟩ := P.operator_relations_of_anticommutation.1.pos
  have hb : ∀ i j, β (B L (P.e i) (P.f i)) (B L (P.e j) (P.f j)) = A i j * β (P.f i) (P.e i) := fun i j => by
    rw [inv, prod_linear_combinations_eq_det_smul, t.he]; simp
  have exi_122 := Set.eq_univ_iff_forall.1 (P.operator_relations_of_anticommutation.1.con {i | β (P.f i) (P.e i) = 0} ⟨o, by simpa [hb, t.two] using z⟩ fun i u j v => by
    have := d2.1.apply i j
    rw [star_trivial, mul_diagonal, mul_diagonal] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (left_ne_zero_of_mul (this.trans_ne (mul_ne_zero v (d1 j).ne'))))
      (by rw [← hb, auxiliary_polynomial_substitution_1, hb, show β _ _ = 0 from u, mul_zero, mul_zero]))
  have dt : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.2 (left_ne_zero_of_mul ((det_mul A (diagonal d)).symm.trans_ne
    (mt exists_mulVec_eq_zero_iff.2 fun ⟨v, a, b⟩ => (d2.dotProduct_mulVec_pos a).ne' (by rw [b, dotProduct_zero]))))
  obtain ⟨y, hy⟩ : ∃ y : Fin r → ℂ, ∀ i, ∑ j, y j * A i j = 1 := ⟨fun j => (A.det : ℂ)⁻¹ * (A.adjugate *ᵥ 1) j, fun i => by
    have : ∑ j, A i j * (A.adjugate *ᵥ 1) j = A.det := (congrFun (mulVec_mulVec 1 A _) i).trans (by rw [mul_adjugate]; simp)
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [inv_mul_eq_one₀ dt, ← this]; push_cast; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
  let H := Submodule.span ℂ (Set.range fun i => B L (P.e i) (P.f i))
  have a : ∀ x ∈ H, ∀ i, B L x (P.e i) ∈ eventually_zero_of_wronskian_eq_zero L P.e P.e ∧ B L x (P.f i) ∈ eventually_zero_of_wronskian_eq_zero L P.f P.f := fun x u i =>
    ((Submodule.span_le (p := (eventually_zero_of_wronskian_eq_zero L P.e P.e).comap ((B L).flip (P.e i)) ⊓ (eventually_zero_of_wronskian_eq_zero L P.f P.f).comap ((B L).flip (P.f i)))).2
      (Set.range_subset_iff.2 fun j => ⟨Submodule.mem_comap.2 (by rw [LinearMap.flip_apply, t.he]; exact Submodule.smul_mem _ _ (basis_vector_mem i)),
        Submodule.mem_comap.2 (by rw [LinearMap.flip_apply, t.weighted_product_bound]; exact Submodule.smul_mem _ _ (basis_vector_mem i))⟩) u :)
  have b : ∀ i j, B L (P.e j) (P.f i) ∈ H := fun i j => by
    obtain rfl | c := eq_or_ne j i
    exacts [Submodule.subset_span ⟨j, rfl⟩, Set.mem_of_eq_of_mem (t.lie_generators_eq_smul j i c) H.zero_mem]
  have exists_subst_hom_preserving_constant : ∀ T, Lie.Sub L (trdeg_of_independent_coordinate_polynomials L T T ⊓ T) := fun T x u y v => ⟨transcendental_parameter_sub_const le_rfl x u.1 y v.1, mem_bilinear_preimage_iff.1 u.1 y v.2⟩
  have c : ∀ i, eventually_zero_of_wronskian_eq_zero L P.e P.f ≤ LinearMap.ker (β (B L (P.e i) (P.f i))) := fun i => (valuation_mixed_terms_le (exists_subst_hom_preserving_constant (H ⊔ (eventually_zero_of_wronskian_eq_zero L P.e P.e ⊔ eventually_zero_of_wronskian_eq_zero L P.f P.f)))
    fun j => ⟨by rw [sup_comm (eventually_zero_of_wronskian_eq_zero L P.e P.e)]; exact pairing_submodule_inclusion (fun x u i => (a x u i).symm) b j,
      pairing_submodule_inclusion a (fun i j => Set.mem_of_eq_of_mem (prod_linear_combinations_eq_det_smul _ _) (H.neg_mem (b j i))) j⟩).trans (inf_le_right.trans (sup_le (Submodule.span_le.2
      (Set.range_subset_iff.2 fun j => (hb i j).trans (mul_eq_zero_of_right _ (exi_122 i)))) (sup_le
      (mat_110 inv (ρ := ∑ j, y j • B L (P.e j) (P.f j)) (fun i => by simp [t.he, smul_smul, ← Finset.sum_smul, hy]) (by simp [t.transfer_derivation_bounds]))
      (mat_110 inv (ρ := -∑ j, y j • B L (P.e j) (P.f j)) (fun i => by simp [t.weighted_product_bound, smul_smul, ← Finset.sum_smul, hy]) (by simp [t.transfer_derivation_bounds])))))
  refine gen P (W := LinearMap.ker β) (fun x _ y (v : β y = 0) => LinearMap.ext fun w => (inv x y w).trans (by simp [v]))
    (fun σ i => ga σ _ (LinearMap.ext fun w => ?_)) (sum_vanishes_iff_on_uniqueness_sets x)
  have := inv (P.e i) (B L (P.e i) (P.f i)) w
  rw [prod_linear_combinations_eq_det_smul (P.e i) w, map_neg, show β _ _ = 0 from c i (eval_eq_zero_of_mapped_theta_vanishing P (sum_vanishes_iff_on_uniqueness_sets w) (basis_vector_mem i)), prod_linear_combinations_eq_det_smul, t.adjoint_intertwining] at this
  simpa using this
end

end finite_scale_index.LT.A
