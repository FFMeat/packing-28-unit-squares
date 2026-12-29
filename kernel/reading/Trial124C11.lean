module
public import WindowTransfer
import TallyReadUcy1240200F
import TallyReadUcy1240201F
namespace Kernel28.Trial124C11
open Division Sq28.Discrete
theorem part2 : Ruled 4227334078 [] :=
  combine (i:=17) (v:=false) (s:=13572881) TallyReadUcy1240200F.ruled TallyReadUcy1240201F.ruled
public theorem complete : Blocked (enabled 4227334078) := finish part2
#print axioms complete
end Kernel28.Trial124C11
