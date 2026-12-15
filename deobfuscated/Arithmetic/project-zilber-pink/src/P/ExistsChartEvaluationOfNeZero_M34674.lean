module
public import P.ExistsDenominatorOfPolynomialRelation_M24849
public import P.TensorLinearMapsCommute_M44952
public import P.ExistsIndependentMinor_M20337

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.number_field_valuation_condition_1

variable {R K ι ν κ θ : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

theorem finrank_cutoff_base_change (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (y : ι → K) (m : ℕ) :
    Module.finrank (localization_relation_of_weighted_sum_eq_zero K h) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m) = Module.finrank R (local_sq_error_cutoff_estimate R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : IsLocalization.Away h (localization_relation_of_weighted_sum_eq_zero K h) := localization_away_of_kernel hinj hh
  have hp : Submonoid.powers h ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hh
  rw [IsLocalization.finrank_eq (localization_relation_of_weighted_sum_eq_zero K h) (Submonoid.powers h) hp]
  let f : local_sq_error_cutoff_estimate R y m →ₗ[R] local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m :=
    { toFun := fun t => ⟨t, mem_local_estimate_of_extension (B' := localization_relation_of_weighted_sum_eq_zero K h) y m t.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hf : IsLocalizedModule (Submonoid.powers h) f :=
    { map_units := fun v => by
        obtain ⟨w, hw⟩ := (IsLocalization.map_units (localization_relation_of_weighted_sum_eq_zero K h) v).exists_left_inv
        rw [Module.End.isUnit_iff]
        refine ⟨fun a b hab => ?_, fun b => ⟨w • b, ?_⟩⟩
        · have e := congrArg (w • ·) hab
          simp only [Module.algebraMap_end_apply, ← algebraMap_smul (localization_relation_of_weighted_sum_eq_zero K h) (v : R), smul_smul, hw,
            one_smul] at e
          exact e
        · simp only [Module.algebraMap_end_apply, ← algebraMap_smul (localization_relation_of_weighted_sum_eq_zero K h) (v : R), smul_smul,
            mul_comm _ w, hw, one_smul]
      surj := fun t => by
        obtain ⟨s, hs, hst⟩ := exists_multiplier_mem_local_cutoff (Submonoid.powers h) y m t.2
        exact ⟨(⟨_, hst⟩, ⟨s, hs⟩), Subtype.ext rfl⟩
      exists_of_eq := fun {a b} hab => ⟨1, by
        have e : (a : K) = b := congrArg (fun z : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m => (z : K)) hab
        rw [one_smul, one_smul]
        exact Subtype.ext e⟩ }
  exact IsLocalizedModule.finrank_eq (Submonoid.powers h) f hp

theorem finrank_pos_of_coord_ne_zero [Finite ι] (hinj : Function.Injective (algebraMap R K)) {y : ι → K} (c : ι) (hc : y c ≠ 0)
    (m : ℕ) : 0 < Module.finrank R (local_sq_error_cutoff_estimate R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Module.Finite R (local_sq_error_cutoff_estimate R y m) := Module.Finite.iff_fg.2 (fg_local_cutoff_ideal y m)
  rw [Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨⟨y c ^ m, coordinate_pow_mem y c m⟩, fun h0 => pow_ne_zero m hc (congrArg Subtype.val h0)⟩

theorem exists_chart_evaluation_of_ne_zero {A : Type} [Field A] {y : ι → K} (hy : ∀ a, y a ≠ 0) (x : R →+* A)
    (s : Algebra.adjoin R (Set.range y) →ₐ[R] R) (c : ι) (hc : x (s ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩) ≠ 0) :
    ∃ e : exists_chart_for_parameter_fiber R y c →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  classical
  let u : Algebra.adjoin R (Set.range y) := ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩
  have hθ : ∀ v : Submonoid.powers u, IsUnit ((Algebra.adjoin R (Set.range y)).val (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp [u, hy c]
  have hχ : ∀ v : Submonoid.powers u, IsUnit ((x.comp (s : Algebra.adjoin R (Set.range y) →+* R)) (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp only [RingHom.comp_apply, map_pow]
    exact (isUnit_iff_ne_zero.2 hc).pow n
  let u₁ : Submonoid.powers u := ⟨u, 1, pow_one u⟩
  let θ : Localization.Away u →ₐ[R] K := IsLocalization.liftAlgHom hθ
  let χ : Localization.Away u →+* A := IsLocalization.lift hχ
  have h_loc_14920 : ∀ (a : Algebra.adjoin R (Set.range y)) (v : Submonoid.powers u),
      θ (IsLocalization.mk' (Localization.Away u) a v) = (a : K) / ((v : Algebra.adjoin R (Set.range y)) : K) := by
    intro a v
    have wed_100 : ((v : Algebra.adjoin R (Set.range y)) : K) ≠ 0 := (hθ v).ne_zero
    rw [eq_div_iff wed_100]
    have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
      (g := ((Algebra.adjoin R (Set.range y)).val : _ →+* K)) hθ a
      (θ (IsLocalization.mk' (Localization.Away u) a v)) v).1 rfl
    simpa [mul_comm] using this.symm
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) z
    rw [h_loc_14920, div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · have : a = 0 := Subtype.ext hz
      simp [this]
    · exact absurd hz (hθ v).ne_zero
  have hle : exists_chart_for_parameter_fiber R y c ≤ θ.range := by
    rw [exists_chart_for_parameter_fiber, Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨IsLocalization.mk' (Localization.Away u)
      (⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin R (Set.range y)) u₁, (h_loc_14920 _ _ :)⟩
  let e := AlgEquiv.ofInjective θ hinj
  refine ⟨χ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle)).toRingHom, fun b => ?_⟩
  change χ ((e.symm.toAlgHom.comp (Subalgebra.inclusion hle)) (algebraMap R _ b)) = x b
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range y)) (Localization.Away u),
    IsLocalization.lift_eq]
  simp

theorem generating_point_base_change_1 [CharZero K] {B : Type} [CommRing B] [Algebra B K] [FaithfulSMul B K]
    [IsNoetherianRing B] [Fintype ι] [LinearOrder ι] [Finite ν] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (P : GeneratingPointData B ν g y) (P' : GeneratingPointData (index_lattice B K) ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.index_eq = P.index_eq) (wed_100 : P'.volume = P.volume) (c₀ : ι)
    (hf : P'.is_admissible_coordinate c₀) (eval2_smul_of_is_homogeneous : coordinate_tuple_condition_1 (index_lattice B K) y) (hg : coordinate_tuple_condition_2 (index_lattice B K) y)
    (h_loc_2874 : ∀ 𝔪 : Ideal (index_lattice B K), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (index_lattice B K) (Set.range y) →ₐ[index_lattice B K] index_lattice B K,
        s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    {n₀ n r : ℕ} (hn₀ : ∀ (B' : Type) [CommRing B'] [Algebra (index_lattice B K) B'] (q m : ℕ), n₀ ≤ m →
      curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := index_lattice B K) y)) (Unit →₀ B'))
        (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := index_lattice B K) y)) (Unit →₀ B')) q m)
    (hn : n₀ ≤ n) (hp : Module.Projective B (local_sq_error_cutoff_estimate B y n)) (hr : Module.finrank B (local_sq_error_cutoff_estimate B y n) = r + 1)
    {L : Type} [Fintype L] (l : L → local_sq_error_cutoff_estimate B y (n + 2) →ₗ[B] B)
    (hl : ∃ s : L → local_sq_error_cutoff_estimate B y (n + 2), ∀ t, t = ∑ j, l j t • s j) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
      LinearIndependent A fun b (j : (Fin g → ν) × Fin g × L) => x (l j.2.2
        ⟨_, P.mem_error_cutoff_succ hy j.1 j.2.1 c₀ (monomial_mem_span_1 _ y (β b))⟩) := by
  have : IsNoetherianRing (index_lattice B K) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) _ inferInstance
  exact localized_module_rank_bound hy P P' hd hc wed_100 c₀ hf eval2_smul_of_is_homogeneous
    (fun I => tensor_kernel_growth_of_nonzero_coordinates hy hg I (hn₀ _ 1 n hn))
    (fun I => tensor_kernel_growth_of_point_condition hy hg I (hn₀ _ 0 n hn))
    (fun 𝔪 _ => h_loc_2874 𝔪 inferInstance) hp hr l hl

theorem graded_decomposition_of_noetherian_action (hS : curve_open_pair_data.polynomial_tensor_condition_1) [IsNoetherianRing R] [CharZero K] [Fintype ι]
    [LinearOrder ι] [Finite ν] [Finite κ] [Finite θ] (hinj : Function.Injective (algebraMap R K)) (σ : K →+* K)
    (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (y : ι → K) (hy : ∀ a, y a ≠ 0) (h_loc_4598 : ∀ a, σ (y a) = y a) (c₀ : ι) (h : κ → R) (hh : ∀ i, h i ≠ 0) (t : θ → R)
    (ht : ∀ a, σ (algebraMap R K (t a)) = 2 * algebraMap R K (t a))
    (hlo_136 : ∀ i, Ideal.span (Set.range fun a => algebraMap R (localization_relation_of_weighted_sum_eq_zero K (h i)) (t a)) = ⊤)
    (P : ∀ i, GeneratingPointData (localization_relation_of_weighted_sum_eq_zero K (h i)) ν g y) (P' : ∀ i, GeneratingPointData (index_lattice (localization_relation_of_weighted_sum_eq_zero K (h i)) K) ν g y)
    (hd : ∀ i j f, (P' i).deriv j f = (P i).deriv j f) (hc : ∀ i, (P' i).index_eq = (P i).index_eq)
    (wed_100 : ∀ i, (P' i).volume = (P i).volume) (hf : ∀ i, (P' i).is_admissible_coordinate c₀)
    (eval2_smul_of_is_homogeneous : ∀ i, coordinate_tuple_condition_1 (localization_relation_of_weighted_sum_eq_zero K (h i)) y) (h_loc_12147 : ∀ i, coordinate_tuple_condition_1 (index_lattice (localization_relation_of_weighted_sum_eq_zero K (h i)) K) y)
    (hg : ∀ i, coordinate_tuple_condition_2 (localization_relation_of_weighted_sum_eq_zero K (h i)) y) (hg' : ∀ i, coordinate_tuple_condition_2 (index_lattice (localization_relation_of_weighted_sum_eq_zero K (h i)) K) y)
    (h_loc_2874 : ∀ i (𝔪 : Ideal (index_lattice (localization_relation_of_weighted_sum_eq_zero K (h i)) K)), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (index_lattice (localization_relation_of_weighted_sum_eq_zero K (h i)) K) (Set.range y) →ₐ[index_lattice (localization_relation_of_weighted_sum_eq_zero K (h i)) K]
        index_lattice (localization_relation_of_weighted_sum_eq_zero K (h i)) K, s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) :
    ∃ (n r L d N : ℕ) (v : Fin L → (Fin (n + 2) → ι) → R)
      (l : ∀ i, Fin L → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (h i)) y (n + 2) →ₗ[localization_relation_of_weighted_sum_eq_zero K (h i)] localization_relation_of_weighted_sum_eq_zero K (h i)), 0 < N ∧
      (∀ i (B' : Type) [CommRing B'] [Algebra (localization_relation_of_weighted_sum_eq_zero K (h i)) B'] (q m : ℕ), n ≤ m →
        curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := localization_relation_of_weighted_sum_eq_zero K (h i)) y)) (Unit →₀ B'))
          (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := localization_relation_of_weighted_sum_eq_zero K (h i)) y)) (Unit →₀ B')) q m) ∧
      (∀ i, Module.Projective (localization_relation_of_weighted_sum_eq_zero K (h i)) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (h i)) y n)) ∧
      (∀ i, Module.finrank (localization_relation_of_weighted_sum_eq_zero K (h i)) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (h i)) y n) = r + 1) ∧
      (∀ j γ, σ (algebraMap R K (v j γ)) = 2 ^ d * algebraMap R K (v j γ)) ∧
      (∀ i j γ, l i j ⟨relation_term_combination y γ, monomial_mem_span_1 _ _ _⟩ = algebraMap R _ (v j γ)) ∧
      (∀ i, ∃ s : Fin L → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (h i)) y (n + 2), ∀ u, u = ∑ j, l i j u • s j) ∧
      ∀ i (A : Type) [Field A] (x : localization_relation_of_weighted_sum_eq_zero K (h i) →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
        LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l i j.2.2
          ⟨_, (P i).mem_error_cutoff_succ hy j.1 j.2.1 c₀ (monomial_mem_span_1 _ y (β b))⟩) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have h_loc_12189 : ∀ i, IsNoetherianRing (localization_relation_of_weighted_sum_eq_zero K (h i)) := fun i => by
    have := localization_away_of_kernel hinj (hh i)
    exact IsLocalization.isNoetherianRing (Submonoid.powers (h i)) _ inferInstance
  have h_loc_24788 : ∀ i, IsNoetherianRing (index_lattice (localization_relation_of_weighted_sum_eq_zero K (h i)) K) := fun i => by
    have := h_loc_12189 i
    exact IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (localization_relation_of_weighted_sum_eq_zero K (h i)) (nonZeroDivisors ℤ)) _
      inferInstance
  choose n₁ hn₁ using fun i => by
    have := h_loc_12189 i
    exact exists_uniform_bound_of_smooth_chart hS hy (hg i) (eval2_smul_of_is_homogeneous i)
  choose n₂ hn₂ using fun i => by
    have := h_loc_24788 i
    exact exists_uniform_bound_of_smooth_chart hS hy (hg' i) (h_loc_12147 i)
  set n := ∑ i, (n₁ i + n₂ i) with hn
  have hle : ∀ i, n₁ i + n₂ i ≤ n := fun i =>
    Finset.single_le_sum (f := fun i => n₁ i + n₂ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h_mem_816 : ∀ i (B' : Type) [CommRing B'] [Algebra (localization_relation_of_weighted_sum_eq_zero K (h i)) B'] (q m : ℕ), n ≤ m →
      curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := localization_relation_of_weighted_sum_eq_zero K (h i)) y)) (Unit →₀ B'))
        (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := localization_relation_of_weighted_sum_eq_zero K (h i)) y)) (Unit →₀ B')) q m :=
    fun i B' _ _ q m hm => hn₁ i B' q m (by have := hle i; omega)
  have h_loc_10773 : ∀ i m, n ≤ m → Module.Projective (localization_relation_of_weighted_sum_eq_zero K (h i)) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (h i)) y m) := fun i m hm => by
    have := h_loc_12189 i
    exact witt_growth_base_change hy (hg i) (eval2_smul_of_is_homogeneous i) fun B' _ _ => h_mem_816 i B' 0 m hm
  obtain ⟨L, d, v, l, h_loc_15804, hlv, hls⟩ :=
    graded_decomposition_of_scaling_action hinj σ hR y h_loc_4598 h hh t ht hlo_136 (n + 2) fun i => h_loc_10773 i _ (by omega)
  have hpos := finrank_pos_of_coord_ne_zero hinj c₀ (hy c₀) n
  have hr : ∀ i, Module.finrank (localization_relation_of_weighted_sum_eq_zero K (h i)) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (h i)) y n) =
      Module.finrank R (local_sq_error_cutoff_estimate R y n) - 1 + 1 := fun i => by
    rw [finrank_cutoff_base_change hinj (hh i)]
    omega
  choose N lie_103 hN using fun i => by
    have := h_loc_12189 i
    exact generating_point_base_change_1 hy (P i) (P' i) (hd i) (hc i) (wed_100 i) c₀ (hf i) (h_loc_12147 i) (hg' i)
      (h_loc_2874 i) (hn₂ i) (by have := hle i; omega) (h_loc_10773 i n le_rfl) (hr i) (l i) (hls i)
  refine ⟨n, _, L, d, ∏ i, N i, v, l, Finset.prod_pos fun i _ => lie_103 i, h_mem_816, fun i => h_loc_10773 i n le_rfl, hr, h_loc_15804,
    hlv, hls, fun i A _ x hx => hN i A x fun h0 => hx ?_⟩
  rw [Nat.cast_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h0

end w_arith.AbelianHeights_1
