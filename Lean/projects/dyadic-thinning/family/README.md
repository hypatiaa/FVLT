# Layer 4 supply and signed block widths

The two comparisons use different populations. The local one counts unreserved ordered slots A and demand B in the residue-1 cut of [Duet](../duet/README.md). B5 and B6 are its first two demand layers. At all four measured heights starting at 420,013 and doubling, these layers alone exceed A. Dropping edge restrictions cannot give an injection within this pool. Two smaller powers of two do have positive slack. Slack alone does not prove feasibility.

The other comparison uses the full slow region at x = ⌈h²/3⌉. Sum signed weights inside each dyadic row block for each folded phase and each of the three groups (heavy, layer 4 and light). For each phase and group, add the absolute values of the block sums to get a width. U sums squared widths over groups and phases. V adds the three widths before squaring in each phase, then sums over phases. D uses the signed group totals in place of widths in U. E is the squared norm after adding the three signed vectors. Every listed height satisfies E ≤ V ≤ x and 3D ≤ 3U ≤ x.

[Lean](../Family.lean) proves the conditional transfers, the cardinality obstruction and arithmetic checks on the supplied integers. The [module replay log](../Family.log) prints axiom dependencies for six declarations. The enumeration is external. Neither the recurrence premises nor a uniform bound on the widths are established. No fast component or principal-window estimate enters the comparison.

|h|A|B5|B6|B|B−A|x|3D|3U|V|E|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|420013|20901731|14350588|6640048|24004268|3102537|58803640057|12192524751|49548545295|41053431589|4100021809|
|840026|104075232|74519852|57372608|144326188|40250956|235214560226|53904906516|177572528196|139712933274|15284750082|
|1680052|495016388|354466620|256840224|733516892|238500504|940858240902|241073151729|856954939365|609946293595|81308806659|
|3360104|2247888233|1733558728|1168682288|4022258296|1774370063|3763432963606|987380780373|3601040938797|2303102623585|358961935681|
|131072|1620368|803272|79968|883240|-737128|5726623062|1633912752|4852730712|4575993040|394668720|
|262144|7386451|4542500|1227888|5831700|-1554751|22906492246|4431227955|15753304803|14702308181|1651630537|
|524288|34428811|25080896|14728992|44659552|10230741|91625968982|25492819329|76079466993|61733203131|8395898255|
|1048576|174365995|126268248|96825264|244678728|70312733|366503875926|83614084995|268075569555|210252809303|30083527243|
|2097152|800710493|589465812|400480224|1272693236|471982743|1466015503702|231539049468|1142764700160|824073928030|73170342118|

## How much does V save?

[Contrast](../Contrast.lean) and its [replay](../Contrast.log) give an exact answer. At each phase take the three widths, square each pairwise difference and sum over all pairs and phases. This is 3U − V. It vanishes precisely when the widths agree in every phase. The improved sufficient condition 3U ≤ x + contrast is equivalent to V ≤ x. This arithmetic identity leaves the uniform bound on V open.
