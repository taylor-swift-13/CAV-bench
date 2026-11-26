float p002_truncate_number(float number)
/*@ Require
      emp
    Ensure
      emp
*/
{
    int integer_part = (int)number;
    return number - (float)integer_part;
}
