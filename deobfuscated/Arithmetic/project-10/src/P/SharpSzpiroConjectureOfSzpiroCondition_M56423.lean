module
public import P.WeierstrassBoundOfNaturalInequality_M75345
public import P.SizeRootEstimate_M54032

public section

namespace Corollaries_1

theorem sharp_szpiro_conjecture_of_szpiro_conditions (hdvd : conductor_pos_and_dvd) (h_arg_10520 : local_index_and_tamagawa_product_bounds) :
    sharp_szpiro_conjecture_6 :=
  real_nat_estimate hdvd h_arg_10520

theorem sharp_szpiro_inequality_of_szpiro_conditions (hdvd : conductor_pos_and_dvd) (h_loc_24136 : sharp_szpiro_bound_condition) :
    sharp_szpiro_inequality_1 :=
  size_root_estimate hdvd h_loc_24136

end Corollaries_1
